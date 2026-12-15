/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexBerlekamp.FactorPolyElab
public meta import HexBerlekamp.IrreducibilityElab
public meta import HexBerlekampZassenhausTheory.FactorTactic
public meta import HexMvFactorTheory.FactoredExpr
public meta import HexReflect.Session
public meta import HexMvFactor
public import HexBerlekamp.FactorPolyElab
public import HexBerlekamp.IrreducibilityElab
public import HexBerlekampZassenhausTheory.FactorTactic
public import HexMvFactorTheory.FactoredExpr
public import HexReflect.Session
public import Lean.Meta.Closure

public section

/-!
The multivariate extension of `factor_poly` and `irreducibility`.

Three input kinds are recognized, in this order:

* closed executable values `f : Hex.MvPoly n Int cmp` for the lexicographic,
  graded lexicographic and graded reverse lexicographic orders. `factor_poly`
  returns an `MvFactored f` and `irreducibility` proves `MvHensel.Irred f`;
* structurally reifiable `P : MvPolynomial (Fin n) ℤ` (built from `X i`, `C c`,
  numerals, `+`, `-`, `*`, negation and literal powers). `factor_poly` returns a
  `Factored P` and `irreducibility` proves `Irreducible P`;
* any other expression in a commutative ring, open or closed. hex-reflect
  reifies it to an `MvPoly` over an atom table, and `factor_poly` returns a
  `FactoredExpr`, whose irreducibility claims are *formal*. `irreducibility`
  declines on this arm, because irreducibility does not transport through
  the evaluation of the atoms.

The factor search (`completeWith` with the Kronecker route disabled), the
univariate certificate search for the obligations, and the polynomial
evaluation all run as untrusted compiled code at elaboration time. The
emitted term contains reified literal data, one auxiliary theorem replaying
`checkComplete` (or `checkIrred`) in the kernel, one auxiliary theorem
replaying the univariate certificate cover, and the representation lemmas.
The Kronecker constructor is outside the kernel replay closure, so an input
whose factors are certified only by Kronecker is declined.
-/

namespace HexMvFactorTheory.FactorTactic

open Lean Meta Elab
open Hex Hex.MvFactor
open Hex.FactorTactic (ExtensionResult)

/-! # Orders the direct arm can instantiate -/

/-- The monomial orders whose comparator the direct `MvPoly` arm can rebuild
at runtime. -/
meta inductive KnownOrder where
  | lex
  | grlex
  | grevlex

/-- The comparator of a known order. -/
meta def KnownOrder.cmp : KnownOrder → (n : Nat) → Mono n → Mono n → Ordering
  | .lex, _ => Mono.lex
  | .grlex, _ => Mono.grlex
  | .grevlex, _ => Mono.grevlex

meta instance KnownOrder.instOrder (o : KnownOrder) (n : Nat) :
    IsMonomialOrder (o.cmp n) :=
  match o with
  | .lex => show IsMonomialOrder (@Mono.lex n) from inferInstance
  | .grlex => show IsMonomialOrder (@Mono.grlex n) from inferInstance
  | .grevlex => show IsMonomialOrder (@Mono.grevlex n) from inferInstance

/-- The declaration names of a known order: comparator, `TransCmp`,
`LawfulEqCmp` and `IsMonomialOrder` instances. -/
meta def KnownOrder.names : KnownOrder → Name × Name × Name × Name
  | .lex => (``Mono.lex, ``Mono.instLexTransCmp, ``Mono.instLexLawfulEqCmp,
      ``Mono.instLexOrder)
  | .grlex => (``Mono.grlex, ``Mono.instGrlexTransCmp, ``Mono.instGrlexLawfulEqCmp,
      ``Mono.instGrlexOrder)
  | .grevlex => (``Mono.grevlex, ``Mono.instGrevlexTransCmp,
      ``Mono.instGrevlexLawfulEqCmp, ``Mono.instGrevlexOrder)

/-- Recognize `@Mono.lex n`, `@Mono.grlex n` or `@Mono.grevlex n`. -/
meta def KnownOrder.ofExpr? (cmpE : Expr) : Option KnownOrder :=
  if cmpE.isAppOfArity ``Mono.lex 1 then some .lex
  else if cmpE.isAppOfArity ``Mono.grlex 1 then some .grlex
  else if cmpE.isAppOfArity ``Mono.grevlex 1 then some .grevlex
  else none

/-- Quoted comparator data at one arity. -/
meta structure OrderCtx where
  n : Nat
  nE : Expr
  cmpE : Expr
  transE : Expr
  eqE : Expr
  orderE : Expr

/-- The quoted comparator data of a known order at arity `n`. -/
meta def KnownOrder.ctx (o : KnownOrder) (n : Nat) : OrderCtx :=
  let (c, t, q, r) := o.names
  let nE := mkNatLit n
  { n, nE, cmpE := mkApp (mkConst c) nE, transE := mkApp (mkConst t) nE,
    eqE := mkApp (mkConst q) nE, orderE := mkApp (mkConst r) nE }

/-! # Reification of literal data -/

/-- `Fin.mk i _ : Fin k`, with a decided bound. -/
meta def reifyFin (k i : Nat) : MetaM Expr := do
  let h ← mkDecideProof (← mkLt (mkNatLit i) (mkNatLit k))
  return mkApp3 (mkConst ``Fin.mk) (mkNatLit k) (mkNatLit i) h

/-- `fun j : Fin k => [v₀, …].getD j.val d`. -/
meta def reifyFinFn (k : Nat) (ty : Expr) (vals : List Expr) (dflt : Expr) :
    MetaM Expr := do
  let finTy := mkApp (mkConst ``Fin) (mkNatLit k)
  withLocalDeclD `j finTy fun j => do
    let lst := Hex.FactorTactic.listLit ty vals
    let body := mkApp4 (mkConst ``List.getD [.zero]) ty lst
      (mkApp2 (mkConst ``Fin.val) (mkNatLit k) j) dflt
    mkLambdaFVars #[j] body

/-- The quoted integer-coefficient instances used by literal polynomials. -/
meta structure IntInsts where
  zero : Expr
  add : Expr
  beq : Expr
  lawful : Expr
  ring : Expr

/-- Synthesize the integer instances once. -/
meta def IntInsts.get : MetaM IntInsts := do
  let intE := mkConst ``Int
  let zero ← synthInstance (mkApp (mkConst ``Zero [.zero]) intE)
  let add ← synthInstance (mkApp (mkConst ``Add [.zero]) intE)
  let beq ← synthInstance (mkApp (mkConst ``BEq [.zero]) intE)
  let lawful ← synthInstance (mkApp2 (mkConst ``LawfulBEq [.zero]) intE beq)
  let ring ← synthInstance (mkApp (mkConst ``Lean.Grind.CommRing [.zero]) intE)
  return { zero, add, beq, lawful, ring }

/-- A literal polynomial `ofIntTerms id [(m, c), …]`. -/
meta def reifyPoly (I : IntInsts) (ctx : OrderCtx) {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n Int cmp) : Expr :=
  let intE := mkConst ``Int
  mkAppN (mkConst ``Hex.Reflect.ofIntTerms)
    #[ctx.nE, intE, I.zero, I.add, I.beq, I.lawful, ctx.cmpE, ctx.transE, ctx.eqE,
      mkApp (mkConst ``id [.one]) intE, Hex.Reflect.quoteTerms n p.termsList]

/-- The `ZMod64.Prime` literal for a word-sized prime, with its primality
replayed by trial division in the kernel. -/
meta def reifyPrime (P : ZMod64.Prime) : MetaM Expr := do
  let pE := mkNatLit P.m
  let boundsE := Hex.CertificateSyntax.reifyBounds pE
  let modulus := mkApp2 (mkConst ``ZMod64.Modulus.mk) pE boundsE
  let hprime := mkApp2 (mkConst ``Hex.Nat.isPrimeTrial_isPrime) pE
    Hex.CertificateSyntax.reflTrue
  return mkApp2 (mkConst ``ZMod64.Prime.mk) modulus hprime

/-- Common leading arguments of a certificate constructor:
`R`, its ring instance, the leaf family, and the order at the result arity. -/
meta def certHead (I : IntInsts) (ctx : OrderCtx) : Array (Option Expr) :=
  let leafE := mkApp2 (mkConst ``Hex.MvPoly.RatLeaf [.zero]) (mkConst ``Int) I.ring
  #[some (mkConst ``Int), some I.ring, some leafE, some ctx.nE, some ctx.cmpE,
    some ctx.transE, some ctx.eqE]

mutual

/-- Reify a coprimality certificate over `Int` produced by the integer gcd. -/
meta partial def reifyCoprime (I : IntInsts) (ctx : OrderCtx) : {n : Nat} →
    {cmp : Mono n → Mono n → Ordering} → [Std.TransCmp cmp] → [Std.LawfulEqCmp cmp] →
    MvPoly.Cert.Coprime Int (MvPoly.RatLeaf Int) n cmp → MetaM Expr
  | _, _, _, _, @MvPoly.Cert.Coprime.unit _ _ _ _ _ _ _ => mkAppOptM ``MvPoly.Cert.Coprime.unit (certHead I ctx)
  | _, _, _, _, @MvPoly.Cert.Coprime.base _ _ _ _ _ _ u v =>
      mkAppOptM ``MvPoly.Cert.Coprime.base
        #[some (mkConst ``Int), some I.ring,
          some (mkApp2 (mkConst ``Hex.MvPoly.RatLeaf [.zero]) (mkConst ``Int) I.ring),
          some ctx.cmpE, some ctx.transE, some ctx.eqE, some (toExpr u), some (toExpr v)]
  | _, _, _, _, @MvPoly.Cert.Coprime.bezout _ _ _ _ _ _ _ u v =>
      mkAppOptM ``MvPoly.Cert.Coprime.bezout
        (certHead I ctx ++ #[some (reifyPoly I ctx u), some (reifyPoly I ctx v)])
  | _, _, _, _, @MvPoly.Cert.Coprime.leaf _ _ _ _ _ _ _ _ => throwError "factor_poly: internal error: a rational-lift leaf in an \
      integer certificate; please report this"
  | _, _, _, _, @MvPoly.Cert.Coprime.split _ _ _ m _ _ _ i _ _ P φ a α β left right rest => do
      let _ := φ
      let low := KnownOrder.lex.ctx m
      let PE ← reifyPrime P
      let pE := mkNatLit P.m
      let boundsE := Hex.CertificateSyntax.reifyBounds pE
      let zmodTy := Hex.CertificateSyntax.zmodType pE boundsE
      let aE ← reifyFinFn m zmodTy
        ((List.finRange m).map fun j => Hex.CertificateSyntax.reifyZMod64 pE boundsE
          (@ZMod64.toNat P.m P.bounds (a j)))
        (Hex.CertificateSyntax.reifyZMod64 pE boundsE 0)
      let αE := Hex.CertificateSyntax.reifyFpPolyOfNats pE boundsE
        (@Hex.CertificateSyntax.fpCoeffNats P.m P.bounds α)
      let βE := Hex.CertificateSyntax.reifyFpPolyOfNats pE boundsE
        (@Hex.CertificateSyntax.fpCoeffNats P.m P.bounds β)
      mkAppOptM ``MvPoly.Cert.Coprime.split
        (certHead I { ctx with nE := mkNatLit m } ++
          #[some (← reifyFin (m + 1) i.val), some low.cmpE, some low.orderE, some PE,
            some (mkApp (mkConst ``MvPoly.intCoeffHom) PE), some aE, some αE, some βE,
            some (← reifyContent I low left), some (← reifyContent I low right),
            some (← reifyCoprime I low rest)])
  | _, _, _, _, @MvPoly.Cert.Coprime.splitBezout _ _ _ m _ _ _ i _ _ u v r left right rest => do
      let low := KnownOrder.lex.ctx m
      mkAppOptM ``MvPoly.Cert.Coprime.splitBezout
        (certHead I { ctx with nE := mkNatLit m } ++
          #[some (← reifyFin (m + 1) i.val), some low.cmpE, some low.orderE,
            some (reifyPoly I ctx u), some (reifyPoly I ctx v), some (reifyPoly I low r),
            some (← reifyContent I low left), some (← reifyContent I low right),
            some (← reifyCoprime I low rest)])

  | _, _, _, _, @MvPoly.Cert.Coprime.probes _ _ _ m _ _ _ _ _ P φ probes u v => do
      let _ := φ
      let low := KnownOrder.lex.ctx m
      let PE ← reifyPrime P
      let pE := mkNatLit P.m
      let boundsE := Hex.CertificateSyntax.reifyBounds pE
      let zmodTy := Hex.CertificateSyntax.zmodType pE boundsE
      let probeTy := mkApp2 (mkConst ``MvPoly.Cert.Probe) PE (mkNatLit m)
      let optTy := mkApp (mkConst ``Option [.zero]) probeTy
      let probesE ← probes.mapM fun
        | none => pure (mkApp (mkConst ``Option.none [.zero]) probeTy)
        | some probe => do
            let aE ← reifyFinFn m zmodTy
              ((List.finRange m).map fun j => Hex.CertificateSyntax.reifyZMod64 pE boundsE
                (@ZMod64.toNat P.m P.bounds (probe.point j)))
              (Hex.CertificateSyntax.reifyZMod64 pE boundsE 0)
            let αE := Hex.CertificateSyntax.reifyFpPolyOfNats pE boundsE
              (@Hex.CertificateSyntax.fpCoeffNats P.m P.bounds probe.left)
            let βE := Hex.CertificateSyntax.reifyFpPolyOfNats pE boundsE
              (@Hex.CertificateSyntax.fpCoeffNats P.m P.bounds probe.right)
            pure (mkApp2 (mkConst ``Option.some [.zero]) probeTy
              (mkApp5 (mkConst ``MvPoly.Cert.Probe.mk) PE (mkNatLit m) aE αE βE))
      mkAppOptM ``MvPoly.Cert.Coprime.probes
        (certHead I { ctx with nE := mkNatLit m } ++
          #[some low.cmpE, some low.orderE, some PE,
            some (mkApp (mkConst ``MvPoly.intCoeffHom) PE),
            some (Hex.FactorTactic.listLit optTy probesE),
            some (Hex.Reflect.quoteTerms (m + 1) u),
            some (Hex.Reflect.quoteTerms (m + 1) v)])

/-- Reify a gcd certificate. -/
meta partial def reifyGcd (I : IntInsts) (ctx : OrderCtx) : {n : Nat} →
    {cmp : Mono n → Mono n → Ordering} → [Std.TransCmp cmp] → [Std.LawfulEqCmp cmp] →
    MvPoly.Cert.Gcd Int (MvPoly.RatLeaf Int) n cmp → MetaM Expr
  | _, _, _, _, @MvPoly.Cert.Gcd.mk _ _ _ _ _ _ _ g l r c => do
      mkAppOptM ``MvPoly.Cert.Gcd.mk
        (certHead I ctx ++ #[some (reifyPoly I ctx g), some (reifyPoly I ctx l),
          some (reifyPoly I ctx r), some (← reifyCoprime I ctx c)])

/-- Reify a content certificate. -/
meta partial def reifyContent (I : IntInsts) (ctx : OrderCtx) : {n : Nat} →
    {cmp : Mono n → Mono n → Ordering} → [Std.TransCmp cmp] → [Std.LawfulEqCmp cmp] →
    MvPoly.Cert.Content Int (MvPoly.RatLeaf Int) n cmp → MetaM Expr
  | _, _, _, _, @MvPoly.Cert.Content.mk _ _ _ _ _ _ _ v steps => do
      mkAppOptM ``MvPoly.Cert.Content.mk
        (certHead I ctx ++ #[some (reifyPoly I ctx v), some (← reifySteps I ctx steps)])

/-- Reify a list of gcd steps. -/
meta partial def reifySteps (I : IntInsts) (ctx : OrderCtx) : {n : Nat} →
    {cmp : Mono n → Mono n → Ordering} → [Std.TransCmp cmp] → [Std.LawfulEqCmp cmp] →
    MvPoly.Cert.Steps Int (MvPoly.RatLeaf Int) n cmp → MetaM Expr
  | _, _, _, _, @MvPoly.Cert.Steps.nil _ _ _ _ _ _ _ => mkAppOptM ``MvPoly.Cert.Steps.nil (certHead I ctx)
  | _, _, _, _, @MvPoly.Cert.Steps.cons _ _ _ _ _ _ _ g rest => do
      mkAppOptM ``MvPoly.Cert.Steps.cons
        (certHead I ctx ++ #[some (← reifyGcd I ctx g), some (← reifySteps I ctx rest)])

end

/-- Reify an irreducibility certificate. The producer uses the
lexicographic order for every lower-arity comparator; the kernel replay
rejects any other guess. -/
meta partial def reifyIrred (I : IntInsts) (ctx : OrderCtx) : {n : Nat} →
    {cmp : Mono n → Mono n → Ordering} → [Std.TransCmp cmp] → [Std.LawfulEqCmp cmp] →
    IrredCert n cmp → MetaM Expr
  | _, _, _, _, @IrredCert.degreeOne m _ _ _ i _ _ prim => do
      let low := KnownOrder.lex.ctx m
      mkAppOptM ``IrredCert.degreeOne
        #[some (mkNatLit m), some ctx.cmpE, some ctx.transE, some ctx.eqE,
          some (← reifyFin (m + 1) i.val), some low.cmpE, some low.orderE,
          some (← reifyContent I low prim)]
  | _, _, _, _, @IrredCert.image m _ _ _ i _ _ point prim => do
      let low := KnownOrder.lex.ctx m
      let pointE ← reifyFinFn m (mkConst ``Int)
        ((List.finRange m).map fun j => toExpr (point j)) (toExpr (0 : Int))
      mkAppOptM ``IrredCert.image
        #[some (mkNatLit m), some ctx.cmpE, some ctx.transE, some ctx.eqE,
          some (← reifyFin (m + 1) i.val), some low.cmpE, some low.orderE,
          some pointE, some (← reifyContent I low prim)]
  | _, _, _, _, @IrredCert.embed m _ _ _ i _ _ sub cert => do
      let low := KnownOrder.lex.ctx m
      mkAppOptM ``IrredCert.embed
        #[some (mkNatLit m), some ctx.cmpE, some ctx.transE, some ctx.eqE,
          some (← reifyFin (m + 1) i.val), some low.cmpE, some low.orderE,
          some (reifyPoly I low sub), some (← reifyIrred I low cert)]
  | _, _, _, _, @IrredCert.kronecker _ _ _ _ _ _ => throwError "factor_poly: internal error: a Kronecker \
      certificate reached reification; please report this"

/-! # Readable factor expressions -/

/-- The syntax of a polynomial from its terms, as a sum of
`c * X i ^ k * …` over the given `C`/`X` constants. -/
meta def termsSyntax {n : Nat} (cName xName : Name) (ts : List (Mono n × Int)) :
    MetaM Term := do
  let cId := mkIdent cName
  let xId := mkIdent xName
  let monoStx (m : Mono n) : MetaM (Option Term) := do
    let mut acc : Option Term := none
    for i in [0:n] do
      let k := m.toArray.getD i 0
      if k == 0 then continue
      let iStx := Syntax.mkNumLit (toString i)
      let base ← `($xId $iStx)
      let pw ← if k == 1 then pure base else
        `($base ^ $(Syntax.mkNumLit (toString k)))
      acc := some (← match acc with
        | none => pure pw
        | some a => `($a * $pw))
    return acc
  let termStx (t : Mono n × Int) : MetaM Term := do
    let abs : Term := Syntax.mkNumLit (toString t.2.natAbs)
    let cLit : Term ← if t.2 < 0 then `(-$abs) else pure abs
    let cTerm : Term := ⟨Syntax.mkApp cId #[cLit]⟩
    match ← monoStx t.1 with
    | none => pure cTerm
    | some m =>
        if t.2 == 1 then pure m
        else if t.2 == -1 then `(-$m)
        else `($cTerm * $m)
  match ts.reverse with
  | [] => pure ⟨Syntax.mkApp cId #[Syntax.mkNumLit "0"]⟩
  | t :: rest => do
      let mut acc ← termStx t
      for s in rest do
        acc ← `($acc + $(← termStx s))
      return acc

/-- Elaborate a readable polynomial at the given type. -/
meta def readable {n : Nat} (cName xName : Name) (ty : Expr)
    (ts : List (Mono n × Int)) : Term.TermElabM Expr := do
  let stx ← termsSyntax cName xName ts
  let e ← Term.elabTermEnsuringType stx ty
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-! # Search -/

/-- The search policy: the default configuration with the Kronecker route
off, since `checkIrred` on that constructor is outside the kernel replay
closure. -/
meta def searchConfig : MvFactor.Config :=
  { Config.default with kronecker := false }

/-- A short rendering of a search failure. -/
meta def failureMessage {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] : Failure n cmp → String
  | .zero => "the input is zero"
  | .point attempts _ => s!"no admissible evaluation point after {attempts} attempts"
  | .lift _ => "the multivariate Hensel lift stopped"
  | .recombine levels => s!"recombination exhausted {levels} levels"
  | .irreducible _ => "a factor has no image, degree-one or embedding \
      certificate; only the Kronecker route, which is outside kernel replay, \
      would certify it"
  | .random _ => "the deterministic random generator failed"

/-- Run the complete factor search (pure, so that the `Type 1` certificate
data never passes through `MetaM`). -/
meta def searchComplete (tactic : String) {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] (f : MvPoly n Int cmp) : Except String (Complete n cmp) :=
  match completeWith searchConfig f with
  | .ok (K, _) =>
      if NoKronecker K.raw then .ok K.raw
      else .error s!"{tactic}: internal error: a Kronecker certificate with the \
        Kronecker route disabled; please report this"
  | .error p => .error s!"{tactic}: the multivariate factor search declined: \
      {failureMessage p.reason}"

/-- The univariate obligation cover: free witnesses and multi-prime
certificates for every obligation. -/
meta def searchObligations (tactic : String) (Fs : List ZPoly) :
    MetaM (Except MessageData (Expr × Expr × Bool)) := do
  match ← HexBerlekampZassenhausTheory.FactorTactic.searchCover tactic Fs with
  | .error why => return .error why
  | .ok (certified, multi) =>
      return .ok (← HexBerlekampZassenhausTheory.FactorTactic.reifyCertifiedList certified,
        ← HexBerlekampZassenhausTheory.FactorTactic.reifyMultiList multi,
        !multi.isEmpty)

/-- Add `type` as an auxiliary theorem proved by `proof`, reporting kernel
rejection as an elaboration error. -/
meta def auxTheorem (tactic what : String) (type proof : Expr) : MetaM Expr := do
  try
    withOptions (Elab.async.set · false) do
      mkAuxTheorem type proof (zetaDelta := true) (cache := false)
  catch ex =>
    throwError "{tactic}: the kernel rejected the {what} replay:\n{ex.toMessageData}"

/-- Prove the `checkComplete`/`checkIrred` hypothesis and the cover
hypothesis of an assembler applied to all its other arguments: the first is
replayed by kernel reduction, the second by the univariate cover replay. -/
meta def closeReplays (tactic : String) (head : Expr) (certifiedE multiE : Expr)
    (hasMulti : Bool) : MetaM Expr := do
  let ty ← whnfD (← inferType head)
  let .forallE _ hTy _ _ := ty
    | throwError "{tactic}: internal error: malformed assembler; please report this"
  let some (_, checkE, _) := hTy.eq?
    | throwError "{tactic}: internal error: malformed replay hypothesis; please report this"
  let hPrf ← try HexBerlekampZassenhausTheory.CertificateReplay.checkProof checkE
    catch ex => throwError "{tactic}: certificate replay failed:\n{ex.toMessageData}"
  let h ← auxTheorem tactic "certificate" hTy hPrf
  let head := mkApp head h
  let ty ← whnfD (← inferType head)
  let .forallE _ coverTy _ _ := ty
    | throwError "{tactic}: internal error: malformed assembler; please report this"
  let some (_, lhs, _) := coverTy.eq?
    | throwError "{tactic}: internal error: malformed cover hypothesis; please report this"
  let factorsE := lhs.appFn!.appFn!.appArg!
  let coverPrf ← HexBerlekampZassenhausTheory.FactorTactic.coverProof factorsE
    certifiedE multiE hasMulti
  let hcover ← auxTheorem tactic "univariate obligation" coverTy coverPrf
  return mkApp head hcover

/-! # Direct `MvPoly` inputs -/

/-- Match `MvPoly n Int cmp` with a literal arity. Returns the arity, the
order and the instance arguments. -/
meta def mvPolyInput? (ty : Expr) : MetaM (Option (Nat × KnownOrder × OrderCtx)) := do
  let ty ← whnfR ty
  let_expr Hex.MvPoly nE R _zero cmpE transE eqE := ty | return none
  unless (← whnfR R).isConstOf ``Int do return none
  let some n ← evalNat (← instantiateMVars nE) | return none
  let some o := KnownOrder.ofExpr? cmpE | return none
  let orderE ← synthInstance (← mkAppM ``IsMonomialOrder #[cmpE])
  return some (n, o, { n, nE, cmpE, transE, eqE, orderE })

/-- The term data of an executable polynomial, for compiled evaluation. -/
def termData {n : Nat} {cmp : Mono n → Mono n → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] (p : MvPoly n Int cmp) : List (List Nat × Int) :=
  p.termsList.map fun t => (t.1.toList, t.2)

private meta unsafe def evalTermDataUnsafe (e : Expr) :
    MetaM (Except String (List (List Nat × Int))) := do
  try
    return .ok (← evalExpr (List (List Nat × Int))
      (← mkAppM ``List #[← mkAppM ``Prod #[← mkAppM ``List #[mkConst ``Nat], mkConst ``Int]])
      (← mkAppM ``termData #[e]))
  catch ex =>
    return .error (← ex.toMessageData.toString)

@[implemented_by evalTermDataUnsafe]
private meta opaque evalTermDataCore (e : Expr) :
    MetaM (Except String (List (List Nat × Int)))

/-- Evaluate a closed `MvPoly n Int cmp` to its runtime value at a known
order. -/
meta def evalMvPoly (tactic : String) (n : Nat) (o : KnownOrder) (e : Expr) :
    MetaM (MvPoly n Int (o.cmp n)) := do
  match ← evalTermDataCore e with
  | .error msg =>
      throwError "{tactic}: failed to evaluate the polynomial{indentExpr e}\n{msg}\
          \nIf it refers to definitions from another module, that module may \
          need to be imported with `public meta import`."
  | .ok data =>
      let mut ts : List (Mono n × Int) := []
      for (m, c) in data do
        if h : m.toArray.size = n then
          ts := ts ++ [(⟨m.toArray, h⟩, c)]
        else
          throwError "{tactic}: internal error: a monomial of the wrong arity"
      return MvPoly.ofTerms ts

/-- Factor search plus obligation search for one polynomial, returning the
content, the factor list, the reified certificates and the cover data. -/
meta def searchFactors (tactic : String) (I : IntInsts) (ctx : OrderCtx) {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp] (f : MvPoly n Int cmp) :
    MetaM (Except MessageData
      (Int × List (MvPoly n Int cmp × Nat) × Expr × Expr × Expr × Bool)) := do
  match searchComplete tactic f with
  | .error why => return .error m!"{why}"
  | .ok K =>
      match ← searchObligations tactic (obligationList K) with
      | .error why => return .error why
      | .ok (certifiedE, multiE, hasMulti) =>
          let certTy ← mkAppOptM ``IrredCert #[some ctx.nE, some ctx.cmpE, some ctx.transE,
            some ctx.eqE]
          let mut certEs : Array Expr := #[]
          for c in K.certs do
            certEs := certEs.push (← reifyIrred I ctx c)
          let certsE ← mkListLit certTy certEs.toList
          return .ok (K.decomp.content,
            K.decomp.factors.map (fun x => (x.factor, x.multiplicity)),
            certsE, certifiedE, multiE, hasMulti)

/-- A factor list literal `[(q, k), …]` from readable factor expressions. -/
meta def factorListE (polyTy : Expr) (qs : List Expr) (ks : List Nat) : MetaM Expr := do
  let pairTy ← mkAppM ``Prod #[polyTy, mkConst ``Nat]
  return Hex.FactorTactic.listLit pairTy
    (← (qs.zip ks).mapM fun (q, k) => mkAppM ``Prod.mk #[q, mkNatLit k])

/-- The `factor_poly` arm for a closed `MvPoly n Int cmp`. -/
meta def factorMvPoly (tactic : String) (fE : Expr) (n : Nat) (o : KnownOrder)
    (ctx : OrderCtx) : Term.TermElabM ExtensionResult := do
  Hex.FactorTactic.checkClosed tactic fE
  let f ← evalMvPoly tactic n o fE
  let polyTy ← inferType fE
  let base := #[ctx.nE, ctx.cmpE, ctx.orderE, fE]
  if f == 0 then
    return .success (mkAppN (mkConst ``MvFactored.ofZero) (base.push
      Hex.CertificateSyntax.reflTrue))
  let I ← IntInsts.get
  match ← searchFactors tactic I ctx f with
  | .error why => return .declined why
  | .ok (c, fs, certsE, certifiedE, multiE, hasMulti) =>
      let qs ← fs.mapM fun x => readable ``Hex.MvPoly.C ``Hex.MvPoly.X polyTy x.1.termsList
      let fsE ← factorListE polyTy qs (fs.map (·.2))
      let head := mkAppN (mkConst ``MvFactored.ofCheck)
        (base ++ #[toExpr c, fsE, certsE, certifiedE, multiE])
      return .success (← closeReplays tactic head certifiedE multiE hasMulti)

/-- The `irreducibility` arm for a closed `MvPoly n Int cmp`. -/
meta def irredMvPoly (tactic : String) (gE : Expr) (n : Nat) (o : KnownOrder)
    (ctx : OrderCtx) : Term.TermElabM ExtensionResult := do
  Hex.FactorTactic.checkClosed tactic gE
  let g ← evalMvPoly tactic n o gE
  let I ← IntInsts.get
  match ← irredProof tactic I ctx g with
  | .error why => return .declined why
  | .ok (certE, certifiedE, multiE, hasMulti) =>
      let head := mkAppN (mkConst ``irred_of_cover)
        #[ctx.nE, ctx.cmpE, ctx.orderE, gE, certE, certifiedE, multiE]
      return .success (← closeReplays tactic head certifiedE multiE hasMulti)
where
  /-- Certificate and obligation search for one polynomial; errors name the
  reason a polynomial is not irreducible. -/
  irredProof (tactic : String) (I : IntInsts) (ctx : OrderCtx) {n : Nat}
      {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp] (g : MvPoly n Int cmp) :
      MetaM (Except MessageData (Expr × Expr × Expr × Bool)) := do
    if g == 0 then throwError "{tactic}: the zero polynomial is not irreducible"
    if g.vars.isEmpty then
      throwError "{tactic}: the polynomial is a constant; constants are not \
          certified by this extension (`C p` is irreducible exactly when `p` is \
          prime, and `MvHensel.Irred` of a constant is decided by its integer)"
    match irredCert? searchConfig g with
    | .ok (cert, _) =>
        match ← searchObligations tactic (obligations g cert) with
        | .error why => return .error why
        | .ok (certifiedE, multiE, hasMulti) =>
            return .ok (← reifyIrred I ctx cert, certifiedE, multiE, hasMulti)
    | .error _ =>
        match completeWith searchConfig g with
        | .ok (K, _) =>
            let D := K.raw.decomp
            let count := D.factors.foldl (fun a x => a + x.multiplicity) 0
            if count ≥ 2 || D.content.natAbs != 1 then
              throwError "{tactic}: the polynomial is not irreducible: factor_poly \
                  finds content {D.content} and {count} irreducible factors \
                  (with multiplicity)"
            return .error m!"{tactic}: no kernel-replayable irreducibility \
                certificate was found"
        | .error p => return .error m!"{tactic}: no kernel-replayable \
            irreducibility certificate was found ({failureMessage p.reason})"

/-! # `MvPolynomial (Fin n) ℤ` inputs -/

/-- Match `MvPolynomial (Fin n) ℤ` with a literal `n`. -/
meta def mvPolynomialInput? (ty : Expr) : MetaM (Option Nat) := do
  -- `MvPolynomial` is reducible, so `whnfR` would unfold it.
  let ty ← instantiateMVars ty
  let_expr MvPolynomial σ R _ := ty | return none
  unless (← whnfR R).isConstOf ``Int do return none
  let_expr Fin nE := (← whnfR σ) | return none
  evalNat (← instantiateMVars nE)

/-- `toMvPolynomial` at `Int` and the graded reverse lexicographic order. -/
meta def tomvE (n : Nat) : MetaM Expr := do
  let ctx := KnownOrder.grevlex.ctx n
  mkAppOptM ``HexMvPolyTheory.toMvPolynomial
    #[some ctx.nE, some (mkConst ``Int), some ctx.cmpE, some ctx.transE,
      some ctx.eqE, none, none]

/-- Certify an integer equality by `decide`. -/
meta def intDecide (tactic : String) (prop : Expr) : MetaM Expr := do
  unless (← whnf (← mkDecide prop)).isConstOf ``Bool.true do
    throwError "{tactic}: failed to certify the coefficient equality{indentExpr prop}"
  mkDecideProof prop

/-- Combine two parsed children through a binary transport lemma. -/
meta def combine (e : Expr) (v : MvPoly n Int Mono.grevlex) (vaE vbE pa pb : Expr)
    (lem op : Name) : MetaM (MvPoly n Int Mono.grevlex × Expr × Expr) := do
  let vE ← mkAppM op #[vaE, vbE]
  let t1 ← mkAppM lem #[vaE, vbE]
  let polyTy ← inferType e
  let fnE ← mkAppOptM op #[some polyTy, some polyTy, some polyTy, none]
  let t2 ← mkCongr (← mkCongrArg fnE pa) pb
  return (v, vE, ← mkEqTrans t1 t2)

/-- A constant leaf `C k` with the transport to the Mathlib scalar `cRhsE`. -/
meta def constLeaf (tactic : String) (n : Nat) (k : Int) (cRhsE : Expr)
    (hTail? : Option Expr) : MetaM (MvPoly n Int Mono.grevlex × Expr × Expr) := do
  let ctx := KnownOrder.grevlex.ctx n
  let kE := toExpr k
  let vE ← mkAppOptM ``Hex.MvPoly.C #[some ctx.nE, some (mkConst ``Int), some ctx.cmpE,
    some ctx.transE, some ctx.eqE, none, none, none, some kE]
  let t1 ← mkAppOptM ``HexMvPolyTheory.toMvPolynomial_C #[some ctx.nE,
    some (mkConst ``Int), some ctx.cmpE, some ctx.transE, some ctx.eqE, none, none,
    none, none, some kE]
  let hc ← intDecide tactic (← mkEq kE cRhsE)
  let some (_, _, rhs) := (← inferType t1).eq?
    | throwError "{tactic}: internal error: malformed transport lemma"
  let prf ← mkEqTrans t1 (← mkCongrArg rhs.appFn! hc)
  match hTail? with
  | none => return (MvPoly.C k, vE, prf)
  | some hTail => return (MvPoly.C k, vE, ← mkEqTrans prf hTail)

/-- The parser-with-proof over `MvPolynomial (Fin n) ℤ` expressions: returns
the executable value, an executable expression denoting it, and a proof that
`toMvPolynomial` of the expression is the input. Named definitions are
unfolded one delta step at a time under a fuel guard. -/
meta partial def parseMv (tactic : String) (n : Nat) (fuel : Nat) (e : Expr) :
    MetaM (MvPoly n Int Mono.grevlex × Expr × Expr) := do
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do
      let (va, vaE, pa) ← parseMv tactic n fuel a
      let (vb, vbE, pb) ← parseMv tactic n fuel b
      combine e (va + vb) vaE vbE pa pb ``HexMvPolyTheory.toMvPolynomial_add ``HAdd.hAdd
  | (``HSub.hSub, #[_, _, _, _, a, b]) => do
      let (va, vaE, pa) ← parseMv tactic n fuel a
      let (vb, vbE, pb) ← parseMv tactic n fuel b
      combine e (va - vb) vaE vbE pa pb ``HexMvPolyTheory.toMvPolynomial_sub ``HSub.hSub
  | (``HMul.hMul, #[_, _, _, _, a, b]) => do
      let (va, vaE, pa) ← parseMv tactic n fuel a
      let (vb, vbE, pb) ← parseMv tactic n fuel b
      combine e (va * vb) vaE vbE pa pb ``HexMvPolyTheory.toMvPolynomial_mul ``HMul.hMul
  | (``Neg.neg, #[_, _, a]) => do
      let (va, vaE, pa) ← parseMv tactic n fuel a
      let vE ← mkAppM ``Neg.neg #[vaE]
      let t1 ← mkAppM ``HexMvPolyTheory.toMvPolynomial_neg #[vaE]
      let negFn ← mkAppOptM ``Neg.neg #[some (← inferType e), none]
      return (-va, vE, ← mkEqTrans t1 (← mkCongrArg negFn pa))
  | (``HPow.hPow, #[_, _, _, _, a, kE]) => do
      let (va, vaE, pa) ← parseMv tactic n fuel a
      let k ← HexPolyZTheory.PolyParse.getNat tactic kE
      let vE ← mkAppM ``HPow.hPow #[vaE, mkNatLit k]
      let t1 ← mkAppM ``HexMvPolyTheory.toMvPolynomial_pow #[vaE, mkNatLit k]
      let polyTy ← inferType e
      let powFn ← mkAppOptM ``HPow.hPow #[some polyTy, some (mkConst ``Nat), some polyTy,
        none]
      let t2 ← mkCongr (← mkCongrArg powFn pa) (← mkEqRefl kE)
      return (va ^ k, vE, ← mkEqTrans t1 t2)
  | (``MvPolynomial.X, #[_, _, _, iE]) => do
      let some ⟨k, i⟩ ← getFinValue? iE
        | throwError "{tactic}: the variable index{indentExpr iE}\nis not a literal"
      unless k == n do throwError "{tactic}: internal error: variable arity"
      if h : i.val < n then
      let ctx := KnownOrder.grevlex.ctx n
      let vE ← mkAppOptM ``Hex.MvPoly.X #[some ctx.nE, some (mkConst ``Int), some ctx.cmpE,
        some ctx.transE, some ctx.eqE, none, none, none, none, some iE]
      let prf ← mkAppOptM ``HexMvPolyTheory.toMvPolynomial_X #[some ctx.nE,
        some (mkConst ``Int), some ctx.cmpE, some ctx.transE, some ctx.eqE, none, none,
        none, none, some iE]
      return (MvPoly.X ⟨i.val, h⟩, vE, prf)
      else throwError "{tactic}: internal error: variable index"
  | (``MvPolynomial.C, #[_, _, _, c]) => do
      let k ← HexPolyZTheory.PolyParse.evalIntCoeff tactic c
      constLeaf tactic n k c none
  | (``DFunLike.coe, args) =>
      if args.size == 6 && args[4]!.getAppFn.isConstOf ``MvPolynomial.C then do
        let c := args[5]!
        let k ← HexPolyZTheory.PolyParse.evalIntCoeff tactic c
        constLeaf tactic n k c none
      else unfold
  | (``OfNat.ofNat, #[_, kE, _]) => do
      let k ← HexPolyZTheory.PolyParse.getNat tactic kE
      let intTy := mkConst ``Int
      let cRhs ← mkAppOptM ``OfNat.ofNat #[some intTy, some (mkRawNatLit k), none]
      let polyTy ← inferType e
      let σ := mkApp (mkConst ``Fin) (KnownOrder.grevlex.ctx n).nE
      let hTail ←
        if k == 0 then mkAppOptM ``MvPolynomial.C_0 #[some intTy, some σ, none]
        else if k == 1 then mkAppOptM ``MvPolynomial.C_1 #[some intTy, some σ, none]
        else do
          let cHom ← mkAppOptM ``MvPolynomial.C #[some intTy, some σ, none]
          mkAppOptM ``map_ofNat #[some intTy, some polyTy, some (← inferType cHom),
            none, none, none, none, some cHom, some (mkRawNatLit k), none]
      constLeaf tactic n (Int.ofNat k) cRhs (some hTail)
  | _ => unfold
where
  unfold : MetaM (MvPoly n Int Mono.grevlex × Expr × Expr) := do
    if fuel == 0 then
      throwError "{tactic}: unsupported polynomial syntax{indentExpr e}"
    match ← unfoldDefinition? e with
    | some e' => parseMv tactic n (fuel - 1) e'
    | none => throwError "{tactic}: unsupported polynomial syntax{indentExpr e}"

/-- The `factor_poly` arm for `MvPolynomial (Fin n) ℤ`. -/
meta def factorMvPolynomial (tactic : String) (P : Expr) (n : Nat) :
    Term.TermElabM ExtensionResult := do
  let (f, fE, hP) ← parseMv tactic n 16 P
  let ctx := KnownOrder.grevlex.ctx n
  let base := #[ctx.nE, ctx.cmpE, ctx.orderE, P, fE, hP]
  if f == 0 then
    return .success (mkAppN (mkConst ``Factored.ofZero) (base.push
      Hex.CertificateSyntax.reflTrue))
  let I ← IntInsts.get
  match ← searchFactors tactic I ctx f with
  | .error why => return .declined why
  | .ok (c, fs, certsE, certifiedE, multiE, hasMulti) =>
      let mvTy ← inferType P
      let execTy ← inferType fE
      -- Readable Mathlib factors, parsed back for their translation proofs.
      let mut parsed : Array (Expr × Expr × Expr) := #[]
      for x in fs do
        let Q ← readable ``MvPolynomial.C ``MvPolynomial.X mvTy x.1.termsList
        let (v, vE, hq) ← parseMv tactic n 16 Q
        unless v == x.1 do
          throwError "{tactic}: internal error: a readable factor does not \
              reparse to itself; please report this"
        parsed := parsed.push (Q, vE, hq)
      let fsE ← factorListE execTy (parsed.toList.map (·.2.1)) (fs.map (·.2))
      let FsE ← factorListE mvTy (parsed.toList.map (·.1)) (fs.map (·.2))
      -- `fs.map (fun x => (e x.1, x.2)) = Fs`, one entry at a time.
      let mut hFs ← mkAppOptM ``map_nil #[some ctx.nE, some ctx.cmpE, some ctx.orderE]
      let mut accE := Hex.FactorTactic.listLit (← mkAppM ``Prod #[execTy, mkConst ``Nat]) []
      let mut accF := Hex.FactorTactic.listLit (← mkAppM ``Prod #[mvTy, mkConst ``Nat]) []
      for ((Q, vE, hq), x) in (parsed.toList.zip fs).reverse do
        hFs := mkAppN (mkConst ``map_cons)
          #[ctx.nE, ctx.cmpE, ctx.orderE, vE, Q, mkNatLit x.2, accE, accF, hq, hFs]
        accE ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[vE, mkNatLit x.2], accE]
        accF ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[Q, mkNatLit x.2], accF]
      let head := mkAppN (mkConst ``Factored.ofCheck)
        (base ++ #[toExpr c, fsE, FsE, hFs, certsE, certifiedE, multiE])
      return .success (← closeReplays tactic head certifiedE multiE hasMulti)

/-- The `irreducibility` arm for `MvPolynomial (Fin n) ℤ`. -/
meta def irredMvPolynomial (tactic : String) (P : Expr) (n : Nat) :
    Term.TermElabM ExtensionResult := do
  let (g, gE, hP) ← parseMv tactic n 16 P
  let ctx := KnownOrder.grevlex.ctx n
  if g.vars.isEmpty && g != 0 then
    throwError "{tactic}: the polynomial{indentExpr P}\nis a constant; constants are \
        not certified by this extension (`C p` is irreducible exactly when `p` is prime)"
  let I ← IntInsts.get
  match ← irredMvPoly.irredProof tactic I ctx g with
  | .error why => return .declined why
  | .ok (certE, certifiedE, multiE, hasMulti) =>
      let head := mkAppN (mkConst ``irreducible_of_cover)
        #[ctx.nE, ctx.cmpE, ctx.orderE, P, gE, hP, certE, certifiedE, multiE]
      return .success (← closeReplays tactic head certifiedE multiE hasMulti)

/-! # The generic expression arm -/

/-- Types a more specific extension owns. The generic arm never captures
them, even after their own extension declines. -/
meta def isPolynomialType (ty : Expr) : MetaM Bool := do
  let owned (e : Expr) : Bool :=
    let fn := e.getAppFn
    fn.isConstOf ``Hex.DensePoly || fn.isConstOf ``Polynomial ||
      fn.isConstOf ``MvPolynomial || fn.isConstOf ``Hex.MvPoly
  let ty ← instantiateMVars ty
  -- `MvPolynomial` is reducible, so test before and after `whnfR`.
  return owned ty.cleanupAnnotations || owned (← whnfR ty)

/-- The diagnostic of the generic `irreducibility` arm. -/
meta def substitutionBoundary (tactic : String) (ty : Expr) : MessageData :=
  m!"{tactic}: an expression in the commutative ring{indentExpr ty}\nis reified \
    over an atom table, and irreducibility of the reified integer polynomial does \
    not transport through the evaluation of the atoms (the formally irreducible \
    `1 + X 0` evaluates to the unit `1` at `X 0 = 0`). Only `factor_poly` handles \
    such expressions, and its irreducibility claims are formal; state the input \
    as an `MvPolynomial (Fin n) ℤ` or a `Hex.MvPoly n Int cmp` for ambient \
    irreducibility."

/-- The `factor_poly` arm for an expression in an arbitrary commutative
ring, through one hex-reflect session. -/
meta def factorExpr (tactic : String) (subject ty : Expr) :
    Term.TermElabM ExtensionResult := do
  if ← isPolynomialType ty then return .notApplicable
  let u ← getDecLevel ty
  let some ringInst ← synthInstance? (mkApp (mkConst ``CommRing [u]) ty)
    | return .notApplicable
  let entry ← match ← Hex.Reflect.reflectRing subject Hex.Reflect.MonoOrder.grevlex with
    | .success entry _ => pure entry
    | .notApplicable => return .notApplicable
    | .declined d _ => return .declined m!"{tactic}: hex-reflect declined: \
        {d.toMessageData}"
    | .failure f => return .declined m!"{tactic}: hex-reflect failed: \
        {f.toMessageData}"
  let conv := entry.conversion
  let n := conv.sealed.n
  let input : MvPoly n Int Mono.grevlex := Hex.Reflect.ofIntTerms id conv.terms
  let inputE := entry.result.value
  let lhs := entry.result.interpretation
  let atomsE := lhs.appFn!.appArg!
  let ctx := KnownOrder.grevlex.ctx n
  let headArgs := #[ty, ringInst, subject, ctx.nE, atomsE, inputE]
  -- The interpretation proof, at the statement's coefficient cast.
  let castE ← withLocalDeclD `z (mkConst ``Int) fun z => do
    mkLambdaFVars #[z] (← mkAppOptM ``Int.cast #[some ty, none, some z])
  let reifiedTy ← mkEq (← mkAppOptM ``Hex.MvPoly.eval₂
    #[some ctx.nE, some (mkConst ``Int), some ty, some ctx.cmpE, some ctx.transE,
      some ctx.eqE, none, none, some castE, some atomsE, some inputE]) subject
  unless ← isDefEq (← inferType entry.result.proof) reifiedTy do
    throwError "{tactic}: internal error: the hex-reflect interpretation is not \
        the statement's evaluation; please report this"
  let reified ← mkExpectedTypeHint entry.result.proof reifiedTy
  if input == 0 then
    return .success (mkAppN (mkConst ``FactoredExpr.ofZero [u])
      (headArgs ++ #[reified, Hex.CertificateSyntax.reflTrue]))
  let I ← IntInsts.get
  match ← searchFactors tactic I ctx input with
  | .error why => return .declined why
  | .ok (c, fs, certsE, certifiedE, multiE, hasMulti) =>
      let polyTy ← inferType inputE
      let qs ← fs.mapM fun x => readable ``Hex.MvPoly.C ``Hex.MvPoly.X polyTy x.1.termsList
      let fsE ← factorListE polyTy qs (fs.map (·.2))
      let decompE ← mkAppOptM ``decompOf
        #[some ctx.nE, some ctx.cmpE, some ctx.orderE, some (toExpr c), some fsE]
      let decompE ← whnfR decompE
      let head := mkAppN (mkConst ``FactoredExpr.ofCheck [u])
        (headArgs ++ #[decompE, certsE, certifiedE, multiE, reified])
      return .success (← closeReplays tactic head certifiedE multiE hasMulti)

/-! # Goal mode -/

/-- Close `MvHensel.Irred g` for a closed `MvPoly` and `Irreducible P` for a
reifiable `MvPolynomial (Fin n) ℤ`; decline on other commutative rings. -/
meta def goalIrred (goal : MVarId) : Tactic.TacticM ExtensionResult := do
  goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    let close (r : ExtensionResult) : MetaM ExtensionResult := do
      match r with
      | .success proof =>
          unless ← isDefEq (← inferType proof) tgt do
            throwError "irreducibility: the certified statement\
                {indentExpr (← inferType proof)}\
                \nis not definitionally equal to the goal{indentExpr tgt}"
          return .success proof
      | r => return r
    if tgt.isAppOfArity ``MvHensel.Irred 4 then
      let gE := tgt.appArg!
      match ← mvPolyInput? (← inferType gE) with
      | some (n, o, ctx) => close (← irredMvPoly "irreducibility" gE n o ctx)
      | none => return .notApplicable
    else
      let_expr Irreducible M _ arg := (← whnfR tgt) | return .notApplicable
      if let some n ← mvPolynomialInput? M then
        return ← close (← irredMvPolynomial "irreducibility" arg n)
      if ← isPolynomialType M then return .notApplicable
      let u ← getDecLevel M
      if (← synthInstance? (mkApp (mkConst ``CommRing [u]) M)).isNone then
        return .notApplicable
      return .declined (substitutionBoundary "irreducibility" M)

end HexMvFactorTheory.FactorTactic

namespace HexMvFactorTheory.FactorTactic

open Lean Elab

/-- The multivariate extension, checked by name from
`Hex.FactorTactic.extensionNames` after every univariate extension; within
it, the direct `MvPoly` arm comes first, then `MvPolynomial (Fin n) ℤ`, and
the generic expression arm last. -/
public meta def extension : Hex.FactorTactic.Extension where
  factorPoly? := fun _stx eP ty _expectedType? => do
    if let some (n, o, ctx) ← mvPolyInput? ty then
      return ← factorMvPoly "factor_poly" eP n o ctx
    if let some n ← mvPolynomialInput? ty then
      return ← factorMvPolynomial "factor_poly" eP n
    factorExpr "factor_poly" eP ty
  irreducibility? := fun _stx eP ty _expectedType? => do
    if let some (n, o, ctx) ← mvPolyInput? ty then
      return ← irredMvPoly "irreducibility" eP n o ctx
    if let some n ← mvPolynomialInput? ty then
      return ← irredMvPolynomial "irreducibility" eP n
    if ← isPolynomialType ty then return .notApplicable
    let u ← Meta.getDecLevel ty
    if (← Meta.synthInstance? (mkApp (mkConst ``CommRing [u]) ty)).isNone then
      return .notApplicable
    return .declined (substitutionBoundary "irreducibility" ty)
  goalIrred? := goalIrred
  openFactorPoly? := fun _stx eP ty _expectedType? => factorExpr "factor_poly" eP ty
  openIrreducibility? := fun _stx _eP ty _expectedType? => do
    if ← isPolynomialType ty then return .notApplicable
    return .declined (substitutionBoundary "irreducibility" ty)

end HexMvFactorTheory.FactorTactic
