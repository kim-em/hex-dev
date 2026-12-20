/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealRoots.TarskiShared

public section

/-! Ordered-field frontend to the shared positive-scaled Tarski kernel.
An explicit sign also supports noncanonical representations without asserting
field or order instances on their storage. -/
namespace Hex.Sturm

variable {E : Type u} [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E] [NatCast E]

/-- The exact three-valued sign for canonical ordered coefficients. -/
@[expose] def orderSign [LT E] [DecidableLT E] (a : E) : Int :=
  if a < 0 then -1 else if a = 0 then 0 else 1

/-- Scale by the inverse of the absolute leading coefficient chosen by `sign`.
For a nonzero polynomial under a lawful interpretation this factor is positive,
controlling coefficient growth without forcing positive-leading entries. When
the storage satisfies `1 * 1 = 1` and `1 ≠ 0`, a nonzero constant becomes the
literal `1` or `-1` rather than the product `c⁻¹ * a`, whose stored
representative need not be reduced. A multiplicative interpretation with
trivial kernel into a field sends the stored `1` to the field's `1` whenever the
guard holds. -/
@[expose] def normalize [Neg E] [Inv E] (sign : E → Int) (p : DensePoly E) : E × DensePoly E :=
  let s := sign p.leadingCoeff
  let c := if s < 0 then -p.leadingCoeff else p.leadingCoeff
  (c, if p.size = 1 ∧ (1 : E) * 1 = 1 ∧ (1 : E) ≠ 0 then
      DensePoly.C (if s < 0 then -1 else 1)
    else DensePoly.scale c⁻¹ p)

/-- A validated head and pair of endpoints, retaining the sign operation used
for validation. Its proof fields bind the stored chain to the exact producer
equation and the endpoints to their guards, so a value can be built only from
those proofs. The squarefree chain is reused by prepared queries. -/
structure PreparedDomain (E : Type u) [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E]
    [NatCast E] [Neg E] [Inv E] where
  /-- The coefficient sign operation used by preparation and endpoint guards. -/
  sign : E → Int
  /-- The literal polynomial whose distinct roots are queried. -/
  head : DensePoly E
  /-- The excluded lower endpoint of the prepared interval. -/
  lower : Endpoint E
  /-- The excluded upper endpoint of the prepared interval. -/
  upper : Endpoint E
  /-- The retained derivative chain validating squarefreeness of the head. -/
  squarefree : SignedRemainderChain E
  /-- The head is nonzero and the endpoints pass order and nonvanishing guards. -/
  endpoints_valid : TarskiCertificate.checkEndpoints (EndpointSigns.ofSign sign) head lower upper = true
  /-- The retained chain ends in a nonzero constant, as preparation requires. -/
  last_constant : SignedRemainderChain.lastIsConstant squarefree = true
  /-- The retained chain is exactly the chain computed for query one. -/
  produced : squarefree = SignedRemainderChain.build sign (normalize sign) head 1

/-- Reuse the same validated head and squarefree chain with new endpoints.
Only the endpoint guards are recomputed; old endpoint evidence is not reused. -/
def PreparedDomain.withEndpoints? [Neg E] [Inv E] (domain : PreparedDomain E)
    (lower upper : Endpoint E) : Option (PreparedDomain E) :=
  if h : TarskiCertificate.checkEndpoints (EndpointSigns.ofSign domain.sign)
      domain.head lower upper = true then
    some { domain with lower := lower, upper := upper, endpoints_valid := h }
  else none

/-- Retargeting succeeds exactly when the new endpoints pass their guards. -/
theorem PreparedDomain.withEndpoints_isSome [Neg E] [Inv E] (domain : PreparedDomain E)
    (lower upper : Endpoint E) :
    (domain.withEndpoints? lower upper).isSome =
      TarskiCertificate.checkEndpoints (EndpointSigns.ofSign domain.sign)
        domain.head lower upper := by
  unfold withEndpoints?
  split <;> simp_all

/-- Successful retargeting retains the literal head, sign and chain, and binds
the returned object to the newly checked endpoints. -/
theorem PreparedDomain.withEndpoints_bindings [Neg E] [Inv E]
    (domain next : PreparedDomain E) (lower upper : Endpoint E)
    (h : domain.withEndpoints? lower upper = some next) :
    next.sign = domain.sign ∧ next.head = domain.head ∧
      next.squarefree = domain.squarefree ∧ next.lower = lower ∧ next.upper = upper := by
  unfold withEndpoints? at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp at h

/-- Validate nonzero head, endpoint guards and a nonzero constant derivative
gcd using the shared chain producer. No query polynomial affects the domain. -/
def prepare [Neg E] [Inv E] (sign : E → Int) (p : DensePoly E) (a b : Endpoint E) :
    Option (PreparedDomain E) :=
  if hg : TarskiCertificate.checkEndpoints (EndpointSigns.ofSign sign) p a b = true then
    let sf := SignedRemainderChain.build sign (normalize sign) p 1
    if hc : SignedRemainderChain.lastIsConstant sf = true then
      some ⟨sign, p, a, b, sf, hg, hc, rfl⟩
    else none
  else none

/-- Exact canonical chain evidence assembles the same value as preparation,
without executing preparation when assembling the retained data. -/
theorem prepare_mk [Neg E] [Inv E] (sign : E → Int) (head : DensePoly E)
    (lower upper : Endpoint E) (squarefree : SignedRemainderChain E)
    (endpoints : TarskiCertificate.checkEndpoints (EndpointSigns.ofSign sign)
      head lower upper = true)
    (last : SignedRemainderChain.lastIsConstant squarefree = true)
    (produced : squarefree = SignedRemainderChain.build sign (normalize sign) head 1) :
    prepare sign head lower upper =
      some ⟨sign, head, lower, upper, squarefree, endpoints, last, produced⟩ := by
  subst squarefree
  unfold prepare
  simp only [endpoints, last, ↓reduceDIte]

/-- Retargeting has the same whole result as fresh preparation, but does not
rebuild the unchanged head's squarefree chain. -/
theorem PreparedDomain.withEndpoints_eq [Neg E] [Inv E] (domain : PreparedDomain E)
    (lower upper : Endpoint E) :
    domain.withEndpoints? lower upper = prepare domain.sign domain.head lower upper := by
  simp only [PreparedDomain.withEndpoints?, prepare, ← domain.produced,
    domain.last_constant, dite_true]

/-- Successful preparation retains exactly the supplied operation and inputs. -/
theorem prepare_eq_some [Neg E] [Inv E] (sign : E → Int) (p : DensePoly E)
    (a b : Endpoint E) (domain : PreparedDomain E)
    (h : prepare sign p a b = some domain) :
    domain.sign = sign ∧ domain.head = p ∧ domain.lower = a ∧ domain.upper = b := by
  unfold prepare at h
  split at h
  · dsimp only at h
    split at h
    · cases Option.some.inj h
      exact ⟨rfl, rfl, rfl, rfl⟩
    · simp at h
  · simp at h

/-- The query chain of a validated domain. Query one reuses the retained
squarefree chain, which is the same producer chain. -/
@[expose] def PreparedDomain.chain [Neg E] [Inv E] (domain : PreparedDomain E)
    (f : DensePoly E) : SignedRemainderChain E :=
  if f = 1 then domain.squarefree
  else SignedRemainderChain.build domain.sign (normalize domain.sign) domain.head f

/-- The query chain is the producer chain for every query polynomial. -/
theorem PreparedDomain.chain_eq [Neg E] [Inv E] (domain : PreparedDomain E) (f : DensePoly E) :
    domain.chain f = SignedRemainderChain.build domain.sign (normalize domain.sign) domain.head f := by
  unfold PreparedDomain.chain
  split
  · rename_i h
    rw [h]
    exact domain.produced
  · rfl

/-- Query a validated domain without repeating its squarefreeness computation. -/
@[expose] def queryPrepared [Neg E] [Inv E] (domain : PreparedDomain E) (f : DensePoly E) : Int :=
  (TarskiCertificate.fromChains domain.sign (EndpointSigns.ofSign domain.sign) () domain.head f domain.lower domain.upper
    domain.squarefree (domain.chain f)).value

/-- Produce a literal query certificate with the caller's full context binding. -/
@[expose] def certifyPrepared [Neg E] [Inv E] {Ctx : Type v} (context : Ctx)
    (domain : PreparedDomain E) (f : DensePoly E) : TarskiCertificate E E Ctx :=
  TarskiCertificate.fromChains domain.sign (EndpointSigns.ofSign domain.sign) context domain.head f domain.lower domain.upper
    domain.squarefree (domain.chain f)

/-- A query-one certificate with fresh literal context and endpoint bindings,
using the existing squarefree chain rather than building it a second time. -/
@[expose] def certifyCountPrepared [Neg E] [Inv E] {Ctx : Type v} (context : Ctx)
    (domain : PreparedDomain E) : TarskiCertificate E E Ctx :=
  TarskiCertificate.fromChains domain.sign (EndpointSigns.ofSign domain.sign) context
    domain.head 1 domain.lower domain.upper domain.squarefree domain.squarefree

/-- Query one using the already stored chain in both certificate positions.
Endpoint sign lists and the query value are recomputed for this domain.
Compare the integer directly or prove nonnegativity before converting to `Nat`;
do not clamp an unexpected negative result. -/
@[expose] def countPrepared [Neg E] [Inv E] (domain : PreparedDomain E) : Int :=
  (certifyCountPrepared () domain).value

/-- Chain reuse preserves the ordinary prepared query-one result. -/
theorem countPrepared_eq [Neg E] [Inv E] (domain : PreparedDomain E) :
    countPrepared domain = queryPrepared domain 1 := by
  simp only [countPrepared, certifyCountPrepared, queryPrepared, PreparedDomain.chain, ↓reduceIte]

/-- Chain reuse preserves the full literal query-one certificate. -/
theorem certifyCountPrepared_eq [Neg E] [Inv E] {Ctx : Type v} (context : Ctx)
    (domain : PreparedDomain E) :
    certifyCountPrepared context domain = certifyPrepared context domain 1 := by
  simp only [certifyCountPrepared, certifyPrepared, PreparedDomain.chain, ↓reduceIte]

/-- The literal context does not affect a prepared certificate's query value. -/
theorem certifyPrepared_value [Neg E] [Inv E] {Ctx : Type v} (context : Ctx)
    (domain : PreparedDomain E) (f : DensePoly E) :
    (certifyPrepared context domain f).value = queryPrepared domain f := rfl

/-- An ordered-field query on finite or infinite endpoints. The `Option`
records mathematical domain failure; signs and arithmetic are total. -/
@[expose] def query [Neg E] [Inv E] (sign : E → Int) (p f : DensePoly E) (a b : Endpoint E) : Option Int :=
  TarskiCertificate.query sign (EndpointSigns.ofSign sign) (normalize sign) p f a b

/-- Count distinct roots on the same domain as a query. Preparation's
squarefree chain is the query-one chain, so it is built once. `rootCount_eq_query`
identifies the result with the query-one answer; the companion theorems
`query_nonneg` and `rootCount_query` prove that the conversion preserves every
lawful query-one answer exactly. -/
@[expose] def rootCount [Neg E] [Inv E] (sign : E → Int) (p : DensePoly E)
    (a b : Endpoint E) : Option Nat :=
  (prepare sign p a b).map fun domain => (countPrepared domain).toNat

/-- Produce a certificate with exact literal context and input bindings. -/
@[expose] def certify [Neg E] [Inv E] {Ctx : Type v} (sign : E → Int) (context : Ctx)
    (p f : DensePoly E) (a b : Endpoint E) : Option (TarskiCertificate E E Ctx) :=
  TarskiCertificate.certify sign (EndpointSigns.ofSign sign) (normalize sign) context p f a b

/-- Certification with any literal context has the same whole query result. -/
theorem certify_value [Neg E] [Inv E] {Ctx : Type v} (sign : E → Int) (context : Ctx)
    (p f : DensePoly E) (a b : Endpoint E) :
    (certify sign context p f a b).map TarskiCertificate.value = query sign p f a b := by
  simp only [certify, query, TarskiCertificate.query, TarskiCertificate.certify]
  split
  · rfl
  · split <;> rfl

/-- Reusing a validated domain gives the same whole result as the ordinary
query, while retaining its existing squarefree chain. -/
theorem query_prepared [Neg E] [Inv E] (domain : PreparedDomain E) (f : DensePoly E) :
    query domain.sign domain.head f domain.lower domain.upper = some (queryPrepared domain f) := by
  simp only [query, TarskiCertificate.query, TarskiCertificate.certify, domain.endpoints_valid, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ← domain.produced, domain.last_constant, Option.map_some,
    queryPrepared, PreparedDomain.chain_eq]

/-- Prepared certification preserves the exact context and input bindings of
ordinary certification. No semantic equality substitutes for those bindings. -/
theorem certify_prepared [Neg E] [Inv E] {Ctx : Type v} (context : Ctx)
    (domain : PreparedDomain E) (f : DensePoly E) :
    certify domain.sign context domain.head f domain.lower domain.upper =
      some (certifyPrepared context domain f) := by
  simp only [certify, TarskiCertificate.certify, domain.endpoints_valid, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, ← domain.produced, domain.last_constant, certifyPrepared,
    PreparedDomain.chain_eq]

/-- Preparation and querying have the same domain, independent of the query
polynomial. -/
theorem prepare_isSome [Neg E] [Inv E] (sign : E → Int) (p f : DensePoly E) (a b : Endpoint E) :
    (prepare sign p a b).isSome = (query sign p f a b).isSome := by
  simp only [prepare, query, TarskiCertificate.query, TarskiCertificate.certify, Option.isSome_map]
  split
  · rename_i hg
    simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_some, Option.isSome_none]
  · rename_i hg
    have hg' := Bool.eq_false_iff.mpr hg
    simp only [hg', Bool.not_false, ↓reduceIte, Option.isSome_none]

/-- Counting through preparation has the same whole result as converting the
ordinary query of one. -/
theorem rootCount_eq_query [Neg E] [Inv E] (sign : E → Int) (p : DensePoly E)
    (a b : Endpoint E) :
    rootCount sign p a b = (query sign p 1 a b).map Int.toNat := by
  unfold rootCount
  cases h : prepare sign p a b with
  | none =>
    have hq := prepare_isSome sign p 1 a b
    rw [h, Option.isSome_none] at hq
    cases hquery : query sign p 1 a b with
    | none => rfl
    | some _ => simp [hquery] at hq
  | some domain =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := prepare_eq_some sign p a b domain h
    simp only [query_prepared, Option.map_some, countPrepared_eq]

/-- Check a field query certificate through the shared finite checker. -/
@[expose] def check {Ctx : Type v} [DecidableEq Ctx] (sign : E → Int) (context : Ctx)
    (p f : DensePoly E) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate E E Ctx) : Bool :=
  TarskiCertificate.check sign (EndpointSigns.ofSign sign) context p f a b value cert

/-- Reuse checked domain evidence through the same shared finite query checker.
Cache misses retain full replay, including for different valid witnesses. -/
@[expose] def checkCached {Ctx : Type v} [DecidableEq Ctx] (sign : E → Int) (context : Ctx)
    (p f : DensePoly E) (a b : Endpoint E) (value : Int)
    (cache : Option (TarskiCertificate.Domain.Checked (Ctx := Ctx) sign (EndpointSigns.ofSign sign)))
    (cert : TarskiCertificate E E Ctx) : Bool :=
  TarskiCertificate.checkCached sign (EndpointSigns.ofSign sign) context p f a b value cache cert

/-- Optional domain reuse preserves the complete field-query checker result. -/
theorem checkCached_eq {Ctx : Type v} [DecidableEq Ctx] (sign : E → Int) (context : Ctx)
    (p f : DensePoly E) (a b : Endpoint E) (value : Int)
    (cache : Option (TarskiCertificate.Domain.Checked (Ctx := Ctx) sign (EndpointSigns.ofSign sign)))
    (cert : TarskiCertificate E E Ctx) :
    checkCached sign context p f a b value cache cert = check sign context p f a b value cert :=
  TarskiCertificate.checkCached_eq sign (EndpointSigns.ofSign sign) context p f a b value cache cert

/-- The signed root sum over a nonzero head with ordered, root-free finite
endpoints. The head need not be squarefree. -/
@[expose] def queryRootSum [Neg E] [Inv E] (sign : E → Int) (p f : DensePoly E)
    (a b : Endpoint E) : Option Int :=
  TarskiCertificate.queryRootSum sign (EndpointSigns.ofSign sign) (normalize sign) p f a b

/-- Produce a root-sum certificate. Its squarefree chain is the placeholder
`SignedRemainderChain.empty`, which `checkRootSum` ignores and `check` rejects. -/
@[expose] def certifyRootSum [Neg E] [Inv E] {Ctx : Type v} (sign : E → Int) (context : Ctx)
    (p f : DensePoly E) (a b : Endpoint E) : Option (TarskiCertificate E E Ctx) :=
  TarskiCertificate.certifyRootSum sign (EndpointSigns.ofSign sign) (normalize sign) context p f a b

/-- Check a root-sum certificate without reading its squarefree chain. -/
@[expose] def checkRootSum {Ctx : Type v} [DecidableEq Ctx] (sign : E → Int) (context : Ctx)
    (p f : DensePoly E) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate E E Ctx) : Bool :=
  TarskiCertificate.checkRootSum sign (EndpointSigns.ofSign sign) context p f a b value cert

/-- Root-sum certification with any literal context has the root-sum query's value. -/
theorem certifyRootSum_value [Neg E] [Inv E] {Ctx : Type v} (sign : E → Int) (context : Ctx)
    (p f : DensePoly E) (a b : Endpoint E) :
    (certifyRootSum sign context p f a b).map TarskiCertificate.value = queryRootSum sign p f a b := by
  simp only [certifyRootSum, queryRootSum, TarskiCertificate.queryRootSum, TarskiCertificate.certifyRootSum]
  split <;> rfl

/-- Complete replay is root-sum replay plus the squarefree witness. -/
theorem check_eq_checkRootSum {Ctx : Type v} [DecidableEq Ctx] (sign : E → Int) (context : Ctx)
    (p f : DensePoly E) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate E E Ctx) :
    check sign context p f a b value cert =
      (checkRootSum sign context p f a b value cert &&
        TarskiCertificate.checkSquarefree sign p cert.squarefree) :=
  TarskiCertificate.check_eq_checkRootSum sign (EndpointSigns.ofSign sign) context p f a b value cert

/-- Accepted replay retains every literal binding, independently of semantic
coefficient interpretation or producer provenance. -/
theorem check_bindings {Ctx : Type v} [DecidableEq Ctx] (sign : E → Int) (context : Ctx)
    (p f : DensePoly E) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate E E Ctx)
    (h : check sign context p f a b value cert = true) :
    cert.context = context ∧ cert.head = p ∧ cert.queryPoly = f ∧
      cert.lower = a ∧ cert.upper = b ∧ cert.value = value := by
  simp only [check, TarskiCertificate.check_eq, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end Hex.Sturm
