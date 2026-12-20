/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealRoots.SignedRemainderChain
public import HexRealRoots.Var

public section

/-! Endpoint signs, Tarski-query production and literal certificate verification. -/
namespace Hex

open scoped Hex

/-- An exact endpoint, including both infinities. -/
inductive Endpoint (E : Type u) where
  | negInf
  | finite (value : E)
  | posInf

/-- Constructor comparison is exposed for ordinary-kernel literal replay. -/
instance [DecidableEq E] : DecidableEq (Endpoint E)
  | .negInf, .negInf | .posInf, .posInf => isTrue rfl
  | .finite a, .finite b =>
    match decEq a b with
    | isTrue h => isTrue (congrArg Endpoint.finite h)
    | isFalse h => isFalse (fun he => h (Endpoint.finite.inj he))
  | .negInf, .finite _ | .negInf, .posInf | .finite _, .negInf |
    .finite _, .posInf | .posInf, .negInf | .posInf, .finite _ => isFalse (by intro h; cases h)

/-- Exact finite comparison and evaluation signs. Endpoint values may belong to
an ordered extension of the coefficient domain, as for integer/dyadic queries. -/
structure EndpointSigns (D : Type u) (E : Type v) [Zero D] [DecidableEq D] where
  compare : E → E → Int
  evalSign : DensePoly D → E → Int

/-- Compare and evaluate finite endpoints using a supplied coefficient sign. -/
@[expose] def EndpointSigns.ofSign {E : Type u} [Zero E] [DecidableEq E] [Sub E] [Add E] [Mul E]
    (sign : E → Int) : EndpointSigns E E where
  compare a b := sign (a - b)
  evalSign p a := sign (p.eval a)

namespace Endpoint

@[expose] def lt [Zero D] [DecidableEq D] (endpointSigns : EndpointSigns D E) :
    Endpoint E → Endpoint E → Bool
  | .negInf, .finite _ | .negInf, .posInf | .finite _, .posInf => true
  | .finite a, .finite b => endpointSigns.compare a b < 0
  | _, _ => false

@[expose] def signAt [Zero D] [DecidableEq D]
    (sign : D → Int) (endpointSigns : EndpointSigns D E) (p : DensePoly D) : Endpoint E → Int
  | .negInf => sign p.leadingCoeff * (if p.natDegree % 2 = 1 then -1 else 1)
  | .finite a => endpointSigns.evalSign p a
  | .posInf => sign p.leadingCoeff

@[expose] def nonvanishing [Zero D] [DecidableEq D] (endpointSigns : EndpointSigns D E)
    (p : DensePoly D) : Endpoint E → Bool
  | .finite a => endpointSigns.evalSign p a != 0
  | _ => true

end Endpoint

/-- Literal inputs/context and finite query evidence. `Ctx` is the caller's full
literal context data, not a hash. A derivative-chain replay proves the
squarefree guard without running a gcd search in the checker. -/
structure TarskiCertificate (D : Type u) (E : Type v) (Ctx : Type w) [Zero D] [DecidableEq D] where
  context : Ctx
  head : DensePoly D
  queryPoly : DensePoly D
  lower : Endpoint E
  upper : Endpoint E
  squarefree : SignedRemainderChain D
  remainders : SignedRemainderChain D
  lowerSigns : Array Int
  upperSigns : Array Int
  lowerVariations : Nat
  upperVariations : Nat
  value : Int

instance {D : Type u} {E : Type v} {Ctx : Type w} [Zero D] [DecidableEq D]
    [DecidableEq E] [DecidableEq Ctx] : DecidableEq (TarskiCertificate D E Ctx) := by
  intro a b
  cases a with
  | mk ac ah aq al au asf ar als aus alv auv av =>
    cases b with
    | mk bc bh bq bl bu bsf br bls bus blv buv bv =>
      exact decidable_of_iff
        (ac = bc ∧ ah = bh ∧ aq = bq ∧ al = bl ∧ au = bu ∧ asf = bsf ∧ ar = br ∧
          als = bls ∧ aus = bus ∧ alv = blv ∧ auv = buv ∧ av = bv)
        (by simp only [TarskiCertificate.mk.injEq])


/-- A nonzero constant terminal gcd is the squarefree criterion; its stored
leading coefficient need not be literal one. -/
@[expose] def SignedRemainderChain.lastIsConstant [Zero D] [DecidableEq D] (chain : SignedRemainderChain D) : Bool :=
  (chain.chain.getD (chain.chain.size - 1) 0).size == 1

namespace TarskiCertificate

variable {D : Type u} {E : Type v} {Ctx : Type w}
variable [Zero D] [DecidableEq D] [One D] [Add D] [Sub D] [Mul D] [NatCast D]

/-- Exact signs of a literal chain at a finite or infinite endpoint. -/
@[expose] def signs (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (chain : Array (DensePoly D)) (endpoint : Endpoint E) : Array Int :=
  Hex.Array.map' (fun p => endpoint.signAt sign endpointSigns p) chain

/-- Nonzero input, strictly ordered endpoints and finite endpoint nonvanishing.
These guards precede all constant and zero-query shortcuts. -/
@[expose] def checkEndpoints (endpointSigns : EndpointSigns D E) (p : DensePoly D)
    (a b : Endpoint E) : Bool :=
  !p.isZero && a.lt endpointSigns b && a.nonvanishing endpointSigns p && b.nonvanishing endpointSigns p

/-- Attach exact endpoint signs and variations to supplied producer chains.
This is shared by ordinary and prepared-domain frontends. -/
@[expose] def fromChains (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (context : Ctx) (p f : DensePoly D) (a b : Endpoint E)
    (squarefree remainders : SignedRemainderChain D) : TarskiCertificate D E Ctx :=
  let lowerSigns := signs sign endpointSigns remainders.chain a
  let upperSigns := signs sign endpointSigns remainders.chain b
  let lowerVariations := signVar lowerSigns.toList
  let upperVariations := signVar upperSigns.toList
  { context := context
    head := p
    queryPoly := f
    lower := a
    upper := b
    squarefree := squarefree
    remainders := remainders
    lowerSigns := lowerSigns
    upperSigns := upperSigns
    lowerVariations := lowerVariations
    upperVariations := upperVariations
    value := (lowerVariations : Int) - upperVariations }

/-- Produce a finite query certificate using the one shared signed-remainder
kernel. The normalizer is a total positive-content backend; field callers may
use `SignedRemainderChain.normalizeId`. No root search or isolation is performed. -/
@[expose] def certify [Neg D] (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (normalize : DensePoly D → D × DensePoly D) (context : Ctx)
    (p f : DensePoly D) (a b : Endpoint E) : Option (TarskiCertificate D E Ctx) :=
  if !checkEndpoints endpointSigns p a b then none else
    let squarefree := SignedRemainderChain.build sign normalize p 1
    if !SignedRemainderChain.lastIsConstant squarefree then none else
      some (fromChains sign endpointSigns context p f a b squarefree (SignedRemainderChain.build sign normalize p f))

/-- The query value of the shared producer. Negative values are retained. -/
@[expose] def query [Neg D] (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (normalize : DensePoly D → D × DensePoly D)
    (p f : DensePoly D) (a b : Endpoint E) : Option Int :=
  (certify sign endpointSigns normalize () p f a b).map TarskiCertificate.value

/-- Bind every literal query input and claimed value before checking evidence. -/
@[expose] def checkBindings [DecidableEq E] [DecidableEq Ctx]
    (context : Ctx) (p f : DensePoly D) (a b : Endpoint E) (value : Int)
    (cert : TarskiCertificate D E Ctx) : Bool :=
  decide (cert.context = context) && decide (cert.head = p) && decide (cert.queryPoly = f) &&
    decide (cert.lower = a) && decide (cert.upper = b) && decide (cert.value = value)

/-- The domain part of finite replay, independent of the query polynomial.
This checks supplied witnesses and never invokes a producer or gcd search. -/
@[expose] def checkDomain (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (p : DensePoly D) (a b : Endpoint E) (squarefree : SignedRemainderChain D) : Bool :=
  checkEndpoints endpointSigns p a b && SignedRemainderChain.checkList sign p 1 squarefree &&
    SignedRemainderChain.lastIsConstant squarefree

/-- The query-dependent part of finite replay. Domain and literal input
bindings are checked separately by the complete checker. -/
@[expose] def checkQuery (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (p f : DensePoly D) (a b : Endpoint E) (value : Int)
    (cert : TarskiCertificate D E Ctx) : Bool :=
  SignedRemainderChain.checkList sign p f cert.remainders &&
    decide (cert.lowerSigns = signs sign endpointSigns cert.remainders.chain a) &&
    decide (cert.upperSigns = signs sign endpointSigns cert.remainders.chain b) &&
    cert.lowerSigns.toList.all (fun s => -1 ≤ s && s ≤ 1) &&
    cert.upperSigns.toList.all (fun s => -1 ≤ s && s ≤ 1) &&
    decide (cert.lowerVariations = signVar cert.lowerSigns.toList) &&
    decide (cert.upperVariations = signVar cert.upperSigns.toList) &&
    decide (value = (cert.lowerVariations : Int) - cert.upperVariations)

/-- Check full literal bindings, both chain replays, exact endpoint signs and
variations. Arithmetic equations use zero differences; input and context
bindings use literal equality. The checker never calls a producer. -/
@[expose] def check [DecidableEq E] [DecidableEq Ctx]
    (sign : D → Int) (endpointSigns : EndpointSigns D E) (context : Ctx)
    (p f : DensePoly D) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate D E Ctx) : Bool :=
  checkBindings context p f a b value cert &&
    checkDomain sign endpointSigns p a b cert.squarefree &&
    checkQuery sign endpointSigns p f a b value cert

/-- Expanded finite replay contract. Factoring the domain and query checks
preserves the Boolean result for every supplied certificate. -/
theorem check_eq [DecidableEq E] [DecidableEq Ctx]
    (sign : D → Int) (endpointSigns : EndpointSigns D E) (context : Ctx)
    (p f : DensePoly D) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate D E Ctx) :
    check sign endpointSigns context p f a b value cert = (
  decide (cert.context = context) && decide (cert.head = p) && decide (cert.queryPoly = f) &&
    decide (cert.lower = a) && decide (cert.upper = b) && decide (cert.value = value) &&
    checkEndpoints endpointSigns p a b &&
    SignedRemainderChain.check sign p 1 cert.squarefree && SignedRemainderChain.lastIsConstant cert.squarefree &&
    SignedRemainderChain.check sign p f cert.remainders &&
    decide (cert.lowerSigns = signs sign endpointSigns cert.remainders.chain a) &&
    decide (cert.upperSigns = signs sign endpointSigns cert.remainders.chain b) &&
    cert.lowerSigns.all (fun s => -1 ≤ s && s ≤ 1) &&
    cert.upperSigns.all (fun s => -1 ≤ s && s ≤ 1) &&
    decide (cert.lowerVariations = signVar cert.lowerSigns.toList) &&
    decide (cert.upperVariations = signVar cert.upperSigns.toList) &&
    decide (value = (cert.lowerVariations : Int) - cert.upperVariations)) := by
  simp only [check, checkBindings, checkDomain, checkQuery, SignedRemainderChain.checkList_eq_check,
    Array.all_toList, Bool.and_assoc]

/-! The root-sum layer: the query value needs only a nonzero head with
root-free finite endpoints. Squarefreeness is separate, reusable evidence. -/

/-- Replay a derivative chain whose terminal gcd is a nonzero constant, the
squarefree part of `checkDomain`. -/
@[expose] def checkSquarefree (sign : D → Int) (p : DensePoly D)
    (squarefree : SignedRemainderChain D) : Bool :=
  SignedRemainderChain.checkList sign p 1 squarefree && SignedRemainderChain.lastIsConstant squarefree

/-- The derivative chain of `p`, when its terminal gcd shows `p` squarefree. -/
@[expose] def squarefree? [Neg D] (sign : D → Int) (normalize : DensePoly D → D × DensePoly D)
    (p : DensePoly D) : Option (SignedRemainderChain D) :=
  let chain := SignedRemainderChain.build sign normalize p 1
  if SignedRemainderChain.lastIsConstant chain then some chain else none

/-- Check literal bindings, the endpoint guards and the query evidence. The
`squarefree` field is not read. -/
@[expose] def checkRootSum [DecidableEq E] [DecidableEq Ctx]
    (sign : D → Int) (endpointSigns : EndpointSigns D E) (context : Ctx)
    (p f : DensePoly D) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate D E Ctx) : Bool :=
  checkBindings context p f a b value cert && checkEndpoints endpointSigns p a b &&
    checkQuery sign endpointSigns p f a b value cert

/-- Produce a root-sum certificate without a squarefree chain. Its
`squarefree` field is the placeholder `SignedRemainderChain.empty`, which
`checkRootSum` never reads and `check` always rejects. -/
@[expose] def certifyRootSum [Neg D] (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (normalize : DensePoly D → D × DensePoly D) (context : Ctx)
    (p f : DensePoly D) (a b : Endpoint E) : Option (TarskiCertificate D E Ctx) :=
  if !checkEndpoints endpointSigns p a b then none else
    some (fromChains sign endpointSigns context p f a b .empty
      (SignedRemainderChain.build sign normalize p f))

/-- The signed root sum over a nonzero head with root-free finite endpoints. -/
@[expose] def queryRootSum [Neg D] (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (normalize : DensePoly D → D × DensePoly D)
    (p f : DensePoly D) (a b : Endpoint E) : Option Int :=
  (certifyRootSum sign endpointSigns normalize () p f a b).map TarskiCertificate.value

theorem checkDomain_eq (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (p : DensePoly D) (a b : Endpoint E) (squarefree : SignedRemainderChain D) :
    checkDomain sign endpointSigns p a b squarefree =
      (checkEndpoints endpointSigns p a b && checkSquarefree sign p squarefree) := by
  simp only [checkDomain, checkSquarefree, Bool.and_assoc]

/-- Complete replay is root-sum replay plus the squarefree witness. -/
theorem check_eq_checkRootSum [DecidableEq E] [DecidableEq Ctx]
    (sign : D → Int) (endpointSigns : EndpointSigns D E) (context : Ctx)
    (p f : DensePoly D) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate D E Ctx) :
    check sign endpointSigns context p f a b value cert =
      (checkRootSum sign endpointSigns context p f a b value cert &&
        checkSquarefree sign p cert.squarefree) := by
  simp only [check, checkRootSum, checkDomain_eq]
  cases checkBindings context p f a b value cert <;> cases checkEndpoints endpointSigns p a b <;>
    cases checkSquarefree sign p cert.squarefree <;>
    cases checkQuery sign endpointSigns p f a b value cert <;> rfl

theorem checkRootSum_of_check [DecidableEq E] [DecidableEq Ctx]
    {sign : D → Int} {endpointSigns : EndpointSigns D E} {context : Ctx}
    {p f : DensePoly D} {a b : Endpoint E} {value : Int} {cert : TarskiCertificate D E Ctx}
    (h : check sign endpointSigns context p f a b value cert = true) :
    checkRootSum sign endpointSigns context p f a b value cert = true := by
  rw [check_eq_checkRootSum, Bool.and_eq_true] at h
  exact h.1

/-- The complete producer is the root-sum producer with the squarefree chain attached. -/
theorem certify_eq [Neg D] (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (normalize : DensePoly D → D × DensePoly D) (context : Ctx)
    (p f : DensePoly D) (a b : Endpoint E) :
    certify sign endpointSigns normalize context p f a b =
      (squarefree? sign normalize p).bind fun squarefree =>
        (certifyRootSum sign endpointSigns normalize context p f a b).map
          fun cert => { cert with squarefree := squarefree } := by
  simp only [certify, certifyRootSum, squarefree?]
  cases checkEndpoints endpointSigns p a b <;>
    cases SignedRemainderChain.lastIsConstant (SignedRemainderChain.build sign normalize p 1) <;> rfl

theorem certifyRootSum_isSome [Neg D] (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (normalize : DensePoly D → D × DensePoly D) (context : Ctx)
    (p f : DensePoly D) (a b : Endpoint E) :
    (certifyRootSum sign endpointSigns normalize context p f a b).isSome =
      checkEndpoints endpointSigns p a b := by
  simp only [certifyRootSum]
  cases checkEndpoints endpointSigns p a b <;> rfl

theorem queryRootSum_isSome [Neg D] (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (normalize : DensePoly D → D × DensePoly D)
    (p f : DensePoly D) (a b : Endpoint E) :
    (queryRootSum sign endpointSigns normalize p f a b).isSome =
      checkEndpoints endpointSigns p a b := by
  simp only [queryRootSum, Option.isSome_map, certifyRootSum_isSome]

theorem checkSquarefree_empty (sign : D → Int) (p : DensePoly D) :
    checkSquarefree sign p .empty = false := by
  have h : SignedRemainderChain.lastIsConstant (SignedRemainderChain.empty : SignedRemainderChain D) = false := rfl
  simp only [checkSquarefree, h, Bool.and_false]

/-- A root-sum certificate never passes complete replay: its squarefree
placeholder is rejected whatever the head. -/
theorem certifyRootSum_check_eq_false [Neg D] [DecidableEq E] [DecidableEq Ctx]
    (sign : D → Int) (endpointSigns : EndpointSigns D E)
    (normalize : DensePoly D → D × DensePoly D) (context : Ctx)
    (p f : DensePoly D) (a b : Endpoint E) (value : Int) (cert : TarskiCertificate D E Ctx)
    (hcert : certifyRootSum sign endpointSigns normalize context p f a b = some cert) :
    check sign endpointSigns context p f a b value cert = false := by
  have hsf : cert.squarefree = .empty := by
    simp only [certifyRootSum] at hcert
    split at hcert
    · contradiction
    · cases Option.some.inj hcert
      rfl
  rw [check_eq_checkRootSum, hsf, checkSquarefree_empty, Bool.and_false]

end TarskiCertificate

/-- Exact dyadic endpoints for integer coefficients. -/
@[expose] def EndpointSigns.intDyadic : EndpointSigns Int Dyadic where
  compare a b := dyadicSign (a - b)
  evalSign p a := dyadicSign (ZPoly.evalDyadic p a)

namespace ZPoly

/-- Positive integer content normalization; the producer calls it only on a
nonzero remainder. It never changes the input head or makes entries monic. -/
@[expose] def normalizeContent (p : ZPoly) : Int × ZPoly :=
  (DensePoly.content p, DensePoly.primitivePart p)

/-- The signed sum at roots in the open interval, with nonzero squarefree input
and root-free endpoints. Invalid mathematical inputs return `none`. -/
@[expose] def tarskiQuery (p f : ZPoly) (I : DyadicInterval) : Option Int :=
  TarskiCertificate.query Int.sign EndpointSigns.intDyadic normalizeContent p f (.finite I.lower) (.finite I.upper)

end ZPoly

/-- The integer/dyadic specialization of the shared literal replay. -/
abbrev IntTarskiCertificate := TarskiCertificate Int Dyadic Unit

namespace IntTarskiCertificate

@[expose] def certify (p f : ZPoly) (I : DyadicInterval) : Option IntTarskiCertificate :=
  TarskiCertificate.certify Int.sign EndpointSigns.intDyadic ZPoly.normalizeContent () p f
    (.finite I.lower) (.finite I.upper)

@[expose] def check (p f : ZPoly) (I : DyadicInterval) (value : Int) (cert : IntTarskiCertificate) : Bool :=
  TarskiCertificate.check Int.sign EndpointSigns.intDyadic () p f (.finite I.lower) (.finite I.upper) value cert

@[expose] def certifyRootSum (p f : ZPoly) (I : DyadicInterval) : Option IntTarskiCertificate :=
  TarskiCertificate.certifyRootSum Int.sign EndpointSigns.intDyadic ZPoly.normalizeContent () p f
    (.finite I.lower) (.finite I.upper)

@[expose] def checkRootSum (p f : ZPoly) (I : DyadicInterval) (value : Int)
    (cert : IntTarskiCertificate) : Bool :=
  TarskiCertificate.checkRootSum Int.sign EndpointSigns.intDyadic () p f (.finite I.lower)
    (.finite I.upper) value cert

end IntTarskiCertificate
end Hex
