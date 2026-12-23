/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexReflectTheory
import HexMvGcd.Instances
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Residue coefficient conformance

**Oracle:** none.
**Mode:** `always`.
**Covered operations:** coefficient selection, matrix-entry reification, and
kernel checking over finite fields and their polynomial rings.
**Covered properties:** residue polynomial equality, retained primality and ring
instances for downstream gcd operations, injectivity for extension fields
and polynomial domains,
and preservation of executable ring operations.
**Covered edge cases:** composite and oversized characteristic, missing domain
and characteristic evidence, domain evidence that a local instance supplies
after a decline in the same session, characteristic evidence that a local
instance supplies or withdraws while a session is growing or supplies after
it has sealed, incompatible ring
operations,
characteristic zero, and unknown characteristic.
-/

namespace Hex.ReflectResidueConformance

open Lean Meta Hex.Reflect HexReflectTheory
open scoped HexModArithTheory.ZMod64

local instance : ZMod64.Bounds 3 := ⟨by decide, by decide⟩
local instance : ZMod64.PrimeModulus 3 := ⟨by decide⟩
local instance : Lean.Grind.IsCharP (ZMod 3) 3 := isCharP_of_charP 3

private def matrixInput (x : ZMod 3) : Matrix (Fin 1) (Fin 1) (ZMod 3) := !![x ^ 3 - x]

private def expected : MvPoly 1 (ZMod64 3) Mono.grevlex :=
  MvPoly.X 0 ^ 3 - MvPoly.X 0

-- These operations must retain their executable implementations under the scope.
example (a b : ZMod64 3) : a * b = ZMod64.mul a b := rfl
example (a : ZMod64 3) (n : Nat) : a ^ n = ZMod64.pow a n := rfl
example (a b : ZMod64 3) : a - b = ZMod64.sub a b := rfl
example : Hex.LawfulGcdOps (ZMod64 3) := inferInstance

example (F : Type u) [Field F] [CharP F 3] : Function.Injective (residueHom 3 F) :=
  residueHom_injective 3 F

private def kernelCheck (xs : Array Expr) (proof : Expr) : MetaM Unit := do
  let name ← mkFreshUserName `Hex.ReflectResidueConformance.proof
  let type ← mkForallFVars xs (← inferType proof)
  let value ← mkLambdaFVars xs proof
  addDecl (.thmDecl { name, levelParams := [], type, value })

/-- info: ZMod 3 matrix: residue coefficients, X₀³ - X₀, kernel accepted -/
#guard_msgs in
run_meta do
  let ty := mkApp (mkConst ``ZMod) (mkNatLit 3)
  withLocalDeclD `x ty fun x => do
    let matrix ← mkAppM ``matrixInput #[x]
    let input ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[x, mkNatLit 3], x]
    let matrixEntry := mkApp2 matrix (toExpr (0 : Fin 1)) (toExpr (0 : Fin 1))
    unless ← isDefEq input matrixEntry do throwError "wrong matrix entry"
    let outcome ← reflectRingBatch #[input] (cfg := { checkProofs := true })
    let .success batch _ := outcome | throwError "{outcome.toMessageData (fun _ => "batch") }"
    let some entry := batch.entries[0]? | throwError "empty batch"
    unless entry.conversion.provider.id == residueCoefficientsId do
      throwError "wrong coefficient provider"
    unless batch.sealed.n == 1 do throwError "wrong atom count"
    let expectedE := mkConst ``expected
    -- The kernel checks the actual quoted residue polynomial against X³ - X,
    -- independently of the source interpretation proof.
    let eq ← mkEq entry.result.value expectedE
    let proof ← mkDecideProof eq
    kernelCheck #[] proof
    let matrixEq ← mkEq entry.result.interpretation matrixEntry
    kernelCheck #[x] (← mkExpectedTypeHint entry.result.proof matrixEq)
    for inst in entry.conversion.provider.auxInstances do
      Meta.check inst
    unless entry.conversion.provider.auxInstances.size == 3 do
      throwError "missing downstream coefficient instances"
    logInfo "ZMod 3 matrix: residue coefficients, X₀³ - X₀, kernel accepted"

private def checkAux (coeffType : Expr) : List Expr → MetaM Unit
  | [] => do
    let target ← mkAppOptM ``Hex.LawfulGcdOps
      #[coeffType, none, none, none, none, none, none]
    Meta.check (← synthInstance target)
    Meta.check (← synthInstance (mkApp (mkConst ``CommRing [.zero]) coeffType))
  | inst :: rest => do
    withLetDecl `coefficientInstance (← inferType inst) inst fun _ =>
      checkAux coeffType rest

local instance : Fact (_root_.Nat.Prime 5) := ⟨by decide⟩

/-- info: ZMod 5: auxiliary instances supply lawful gcd and Mathlib ring -/
#guard_msgs in
run_meta do
  let ty := mkApp (mkConst ``ZMod) (mkNatLit 5)
  withLocalDeclD `x ty fun x => do
    let outcome ← reflectRing x
    let .success entry _ := outcome | throwError "{outcome.toMessageData (fun _ => "entry")}"
    unless entry.conversion.provider.id == residueCoefficientsId do throwError "wrong provider"
    checkAux entry.conversion.provider.coeffType entry.conversion.provider.auxInstances.toList
    kernelCheck #[x] entry.result.proof
    logInfo "ZMod 5: auxiliary instances supply lawful gcd and Mathlib ring"

/-- info: a local instance that is not a free variable is part of the selection key -/
#guard_msgs in
run_meta do
  let ty := mkApp (mkConst ``ZMod) (mkNatLit 5)
  withLocalDeclD `x ty fun x => do
    -- `LocalInstance.fvar` may hold any expression, not only a free variable.
    let entry : LocalInstance := { className := ``Inhabited, fvar := mkConst ``instInhabitedNat }
    let outcome ← withTheReader Meta.Context
      (fun ctx => { ctx with localInstances := ctx.localInstances.push entry }) (reflectRing x)
    let .success entry _ := outcome | throwError "{outcome.toMessageData (fun _ => "entry")}"
    unless entry.conversion.provider.id == residueCoefficientsId do throwError "wrong provider"
  logInfo "a local instance that is not a free variable is part of the selection key"

private def declineProbe (p : Nat) (reason : String) : MetaM Unit := do
  let ty := mkApp (mkConst ``ZMod) (mkNatLit p)
  withLocalDeclD `x ty fun x => do
    let .declined (.providerCondition id message) _ ← reflectRing x
      | throwError "expected a provider condition decline"
    unless id == residueCoefficientsId && message == reason do
      throwError "wrong decline: {message}"

/-- info: composite, modulus one, and oversized characteristic decline with reasons -/
#guard_msgs in
run_meta do
  declineProbe 6 "residue coefficients require prime characteristic"
  declineProbe 1 "residue coefficients require prime characteristic"
  declineProbe 2147483648 "residue coefficients require characteristic p < 2^31"
  declineProbe 4294967291 "residue coefficients require characteristic p < 2^31"
  logInfo "composite, modulus one, and oversized characteristic decline with reasons"

/-- info: zero and unknown characteristic retain integers -/
#guard_msgs in
run_meta do
  let ty := mkConst ``Int
  withLocalDeclD `x ty fun x => do
    Hex.Reflect.run do
      let .success r _ ← reifyCommRing x | throwError "reification declined"
      let ring ← ringOf r
      -- Exercise dispatch's two non-applicable paths independently of the
      -- characteristic instances a particular toolchain provides for Int.
      for charInst? in [none, some (mkConst ``True.intro, 0)] do
        let .notApplicable ← residueCoefficients.recognize { ring with charInst? }
          | throwError "residue provider should not apply"
      let .success entry _ ← ringBatch #[x] | throwError "integer batch declined"
      let some result := entry.entries[0]? | throwError "empty batch"
      unless result.conversion.provider.id == intCoefficientsId do
        throwError "integer fallback changed"
    logInfo "zero and unknown characteristic retain integers"

/-- info: arbitrary characteristic-three field: missing CharP declines, supplied CharP reifies -/
#guard_msgs in
run_meta do
  withLocalDeclD `F (mkSort (.succ .zero)) fun f => do
  withLocalDecl `field .instImplicit (mkApp (mkConst ``Field [.zero]) f) fun field => do
  withLocalDeclD `x f fun x => do
    Hex.Reflect.run do
      let .success r _ ← reifyCommRing x | throwError "reification declined"
      let .declined (.providerCondition _ message) _ ← residueCoeffProvider 3 (← ringOf r)
        | throwError "expected missing CharP decline"
      unless message == "residue coefficients require Mathlib CharP evidence" do
        throwError "wrong decline"
    let charTy ← mkAppOptM ``CharP #[f, none, mkNatLit 3]
    withLocalDecl `char .instImplicit charTy fun char => do
      let charProof ← mkAppOptM ``isCharP_of_charP #[f, none, mkNatLit 3, char]
      withLetDecl `grindChar (← inferType charProof) charProof fun grindChar => do
        let input ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[x, mkNatLit 3], x]
        let outcome ← reflectRing input (cfg := { checkProofs := true })
        let .success entry _ := outcome
          | throwError "{outcome.toMessageData (fun _ => "entry")}"
        unless entry.conversion.provider.id == residueCoefficientsId do
          throwError "wrong provider"
        kernelCheck #[f, field, x, char, grindChar] entry.result.proof
        let eq ← mkEq entry.result.value (mkConst ``expected)
        kernelCheck #[] (← mkDecideProof eq)
        withLocalDecl `otherRing .instImplicit
            (mkApp (mkConst ``Lean.Grind.CommRing [.zero]) f) fun _ => do
          Hex.Reflect.run do
            let .success r _ ← reifyCommRing x | throwError "reification declined"
            let .declined (.providerCondition _ message) _ ← residueCoeffProvider 3 (← ringOf r)
              | throwError "expected incompatible-operation decline"
            unless message ==
                "the classified ring operations do not agree with the Mathlib ring" do
              throwError "wrong decline"
    logInfo "arbitrary characteristic-three field: missing CharP declines, supplied CharP reifies"

/-- Run `k` under a local Mathlib `CharP F 3` instance and the Grind
characteristic evidence it supplies. -/
private def withCharThree (f : Expr) (k : Expr → Expr → ReflectM α) : ReflectM α := do
  let charTy ← mkAppOptM ``CharP #[f, none, mkNatLit 3]
  withLocalDecl `char .instImplicit charTy fun char => do
    let charProof ← mkAppOptM ``isCharP_of_charP #[f, none, mkNatLit 3, char]
    withLetDecl `grindChar (← inferType charProof) charProof fun grindChar => k char grindChar

-- The classification of a carrier follows its characteristic evidence while a
-- session's environment is growing. In the first session, characteristic
-- evidence that a local instance supplies after the carrier was classified
-- selects residue coefficients. In the second, once that local has left scope,
-- the carrier falls back to integers, and neither the conversion nor its proof
-- mentions it. In the third, evidence supplied after sealing is not seen.
/-- info: characteristic evidence added and removed mid-session is seen -/
#guard_msgs in
run_meta do
  withLocalDeclD `F (mkSort (.succ .zero)) fun f => do
  withLocalDecl `field .instImplicit (mkApp (mkConst ``Field [.zero]) f) fun field => do
  withLocalDeclD `x f fun x => do
    let input ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[x, mkNatLit 3], x]
    let cfg : Hex.Reflect.Config := { checkProofs := true }
    let reify (stage : String) : ReflectM ReifiedRing := do
      match ← reifyCommRing input with
      | .success r _ => return r
      | o => throwError "{stage}: {o.toMessageData fun _ => "view"}"
    let prove (stage : String) (r : ReifiedRing) :
        ReflectM (Conversion × EqualityResult) := do
      let s ← sealAtoms
      let c ← match ← convert r s .grevlex with
        | .success c _ => pure c
        | o => throwError "{stage}: {o.toMessageData fun _ => "conversion"}"
      match ← c.mkProof input cfg with
      | .success e _ => return (c, e)
      | o => throwError "{stage}: {o.toMessageData fun _ => "proof"}"
    Hex.Reflect.run (cfg := cfg) do
      let _ ← reify "first reflection"
      withCharThree f fun char grindChar => do
        let (c, e) ← prove "second reflection" (← reify "second reflection")
        unless c.provider.id == residueCoefficientsId do
          throwError "second reflection: expected residue coefficients"
        kernelCheck #[f, field, x, char, grindChar] e.proof
    let (char, c, e) ← Hex.Reflect.run (cfg := cfg) do
      let char ← withCharThree f fun char _ => do
        let _ ← reify "first reflection"
        return char.fvarId!
      let (c, e) ← prove "second reflection" (← reify "second reflection")
      return (char, c, e)
    unless c.provider.id == intCoefficientsId do
      throwError "after scope: expected integer coefficients"
    if c.char?.isSome || e.proof.containsFVar char then
      throwError "after scope: the removed characteristic is still used"
    kernelCheck #[f, field, x] e.proof
    -- After sealing, the recorded classification is kept: the session reuses its
    -- view, and characteristic evidence supplied later leaves integers in use.
    Hex.Reflect.run (cfg := cfg) do
      let _ ← prove "sealed reflection" (← reify "sealed reflection")
      withCharThree f fun char grindChar => do
        let (c, e) ← prove "after sealing" (← reify "after sealing")
        unless c.provider.id == intCoefficientsId do
          throwError "after sealing: expected integer coefficients"
        kernelCheck #[f, field, x, char, grindChar] e.proof
    logInfo "characteristic evidence added and removed mid-session is seen"

private noncomputable def mvX : MvPolynomial (Fin 1) (ZMod 3) := MvPolynomial.X 0

private noncomputable def mvMatrix : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 1) (ZMod 3)) :=
  !![mvX ^ 3 - mvX, 3 * mvX + 1]

private def expectedOne : MvPoly 1 (ZMod64 3) Mono.grevlex := 1

example : Function.Injective (residueHom 3 (MvPolynomial (Fin 1) (ZMod 3))) :=
  residueHom_injective 3 _

/-- Check the quoted polynomials, source equations, and injectivity of the
provider's actual interpretation function in the kernel. -/
private def checkMatrix (p : Nat) (factor : Expr)
    (matrixEntries sources expectedValues : Array Expr) : MetaM Unit := do
  let outcome ← reflectRingBatch sources (cfg := { checkProofs := true })
  let .success batch _ := outcome
    | throwError "{outcome.toMessageData (fun _ => "batch")}"
  unless batch.sealed.n == 1 && batch.entries.size == expectedValues.size &&
      batch.entries.size == matrixEntries.size do
    throwError "wrong matrix shape or atom count: {batch.entries.size}, {batch.sealed.n}"
  for entry in batch.entries, input in matrixEntries, expectedValue in expectedValues do
    let provider := entry.conversion.provider
    unless provider.id == residueCoefficientsId do throwError "wrong coefficient provider"
    let eq ← mkEq entry.result.value expectedValue
    kernelCheck #[] (← mkDecideProof eq)
    let sourceEq ← mkEq entry.result.interpretation input
    kernelCheck #[] (← mkExpectedTypeHint entry.result.proof sourceEq)
    let ty ← inferType input
    let some (bounds : Expr) := provider.auxInstances[0]? | throwError "missing bounds"
    let injective ← mkAppOptM ``residueHom_injective #[mkNatLit p, bounds, ty, none, none]
    let injectiveTy ← mkAppM ``Function.Injective #[provider.interp]
    kernelCheck #[] (← mkExpectedTypeHint injective injectiveTy)
    let some (_, _, rhs) := (← inferType factor).eq? | throwError "expected factorisation"
    kernelCheck #[] (← mkExpectedTypeHint factor (← mkEq provider.interp rhs))
    checkAux provider.coeffType provider.auxInstances.toList

private theorem mvFactor :
    (residueHom 3 (MvPolynomial (Fin 1) (ZMod 3)) : ZMod64 3 → _) =
      (MvPolynomial.C.comp (residueHom 3 (ZMod 3)) : ZMod64 3 → _) :=
  congrArg DFunLike.coe (residueHom_mvPolynomial 3 (Fin 1) (ZMod 3))

/-- info: MvPolynomial over ZMod 3: residue matrix and injective interpretation, kernel accepted -/
#guard_msgs in
run_meta do
  let matrix := mkConst ``mvMatrix
  let matrixEntries := #[0, 1].map fun j =>
    mkApp2 matrix (toExpr (0 : Fin 1)) (toExpr (j : Fin 2))
  let x := mkConst ``mvX
  let ty ← inferType x
  let first ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[x, mkNatLit 3], x]
  let three ← mkAppOptM ``OfNat.ofNat #[ty, mkNatLit 3, none]
  let one ← mkAppOptM ``OfNat.ofNat #[ty, mkNatLit 1, none]
  let second ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[three, x], one]
  checkMatrix 3 (mkConst ``mvFactor) matrixEntries #[first, second] #[mkConst ``expected, mkConst ``expectedOne]
  logInfo "MvPolynomial over ZMod 3: residue matrix and injective interpretation, kernel accepted"

local instance : ZMod64.Bounds 2 := ⟨by decide, by decide⟩

private noncomputable def polyX : Polynomial (ZMod 2) := Polynomial.X

private noncomputable def auditMatrix : Matrix (Fin 3) (Fin 3) (Polynomial (ZMod 2)) :=
  !![polyX, polyX, 0; polyX, 0, polyX; 0, polyX, polyX]

private def auditX : MvPoly 1 (ZMod64 2) Mono.grevlex := MvPoly.X 0
private def auditZero : MvPoly 1 (ZMod64 2) Mono.grevlex := 0

example : Function.Injective (residueHom 2 (Polynomial (ZMod 2))) :=
  residueHom_injective 2 _

private theorem polyFactor :
    (residueHom 2 (Polynomial (ZMod 2)) : ZMod64 2 → _) =
      (Polynomial.C.comp (residueHom 2 (ZMod 2)) : ZMod64 2 → _) :=
  congrArg DFunLike.coe (residueHom_polynomial 2 (ZMod 2))

/-- info: Polynomial over ZMod 2: audit matrix and characteristic-two cancellation, kernel accepted -/
#guard_msgs in
run_meta do
  let matrix := mkConst ``auditMatrix
  let mut matrixEntries := #[]
  let mut sources := #[]
  let x := mkConst ``polyX
  let zero ← mkAppOptM ``OfNat.ofNat #[← inferType x, mkNatLit 0, none]
  let mut expectedValues := #[]
  for i in [:3] do
    for j in [:3] do
      matrixEntries := matrixEntries.push (mkApp2 matrix (toExpr (Fin.ofNat 3 i)) (toExpr (Fin.ofNat 3 j)))
      sources := sources.push (if i + j == 2 then zero else x)
      expectedValues := expectedValues.push
        (mkConst (if i + j == 2 then ``auditZero else ``auditX))
  -- Reify the determinant expression -2 X³ as well as the matrix entries.
  -- Integer coefficients would leave a nonzero quoted polynomial here.
  let cube ← mkAppM ``HPow.hPow #[x, mkNatLit 3]
  let twice ← mkAppM ``HAdd.hAdd #[cube, cube]
  let det ← mkAppM ``Neg.neg #[twice]
  checkMatrix 2 (mkConst ``polyFactor) (matrixEntries.push det) (sources.push det)
    (expectedValues.push (mkConst ``auditZero))
  logInfo "Polynomial over ZMod 2: audit matrix and characteristic-two cancellation, kernel accepted"

end Hex.ReflectResidueConformance

namespace Hex.ReflectResidueClosedConformance

open Lean Meta Hex.Reflect HexReflectTheory

-- No coefficient-ring scope, local bounds, or local Grind characteristic
-- instance is active here. Mathlib discovers the target characteristic.
/-- info: closed scope: executable coefficient instances, kernel accepted -/
#guard_msgs in
run_meta do
  let ty := mkApp (mkConst ``ZMod) (mkNatLit 3)
  withLocalDeclD `x ty fun x => do
    let input ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[x, mkNatLit 3], x]
    let outcome ← reflectRing input (cfg := { checkProofs := true })
    let .success entry _ := outcome
      | throwError "{outcome.toMessageData (fun _ => "entry")}"
    let provider := entry.conversion.provider
    unless provider.id == residueCoefficientsId && entry.conversion.terms.length == 2 do
      throwError "wrong residue conversion"
    unless provider.zeroInst.getAppFn.isConstOf ``Hex.ZMod64.instZero &&
        provider.addInst.getAppFn.isConstOf ``Hex.ZMod64.instAdd do
      throwError "coefficient operations depend on caller scope"
    let name ← mkFreshUserName `Hex.ReflectResidueClosedConformance.proof
    let type ← mkForallFVars #[x] (← inferType entry.result.proof)
    let value ← mkLambdaFVars #[x] entry.result.proof
    addDecl (.thmDecl { name, levelParams := [], type, value })
    logInfo "closed scope: executable coefficient instances, kernel accepted"

local instance : ZMod64.Bounds 7 := ⟨by decide, by decide⟩

/-- info: Grind-only residue carrier: integer fallback, kernel accepted -/
#guard_msgs in
run_meta do
  let ty ← mkAppOptM ``ZMod64 #[mkNatLit 7, none]
  withLocalDeclD `x ty fun x => do
    let input ← mkAppM ``HAdd.hAdd #[x, x]
    let outcome ← reflectRing input (cfg := { checkProofs := true })
    let .success entry _ := outcome
      | throwError "{outcome.toMessageData (fun _ => "entry")}"
    unless entry.reflected.charInst?.map (·.2) == some 7 &&
        entry.conversion.provider.id == intCoefficientsId do
      throwError "Grind-only carrier lost integer fallback"
    Hex.ReflectResidueConformance.kernelCheck #[x] entry.result.proof
    logInfo "Grind-only residue carrier: integer fallback, kernel accepted"

section
open scoped Fin.CommRing

/-- info: Fin with a Mathlib ring: ZMod retry supplies domain evidence -/
#guard_msgs in
run_meta do
  let ty := mkApp (mkConst ``Fin) (mkNatLit 3)
  withLocalDeclD `x ty fun x => do
    let outcome ← reflectRing x (cfg := { checkProofs := true })
    let .success entry _ := outcome
      | throwError "{outcome.toMessageData (fun _ => "entry")}"
    unless entry.conversion.provider.id == residueCoefficientsId do throwError "wrong provider"
    logInfo "Fin with a Mathlib ring: ZMod retry supplies domain evidence"

end

-- Even at the largest supported prime, the certificate follows from the
-- domain characteristic; the kernel does not run trial division.
example (F : Type u) [CommRing F] [IsDomain F] [CharP F 2147483647] :
    ZMod64.PrimeModulus 2147483647 :=
  residuePrime 2147483647 F (by decide)

end Hex.ReflectResidueClosedConformance

namespace Hex.ReflectResidueDeclineConformance

open Lean Meta Hex.Reflect

-- Pin the literal characteristic so inference need not discover it through Nat.lcm.
local instance : CharP (ZMod 3 × ZMod 3) 3 := inferInstance

private def probe (ty : Expr) : MetaM Unit :=
  withLocalDeclD `x ty fun x => do
    let outcome ← reflectRing x
    let .declined (.providerCondition id message) _ := outcome
      | throwError "expected missing domain evidence for {ty}: {outcome.toMessageData (fun _ => "entry")}"
    unless id == HexReflectTheory.residueCoefficientsId &&
        message == "residue coefficients require Mathlib IsDomain evidence" do
      throwError "wrong decline: {message}"

/-- info: prime-characteristic rings without domain evidence decline with a reason -/
#guard_msgs in
run_meta do
  -- A concrete prime modulus without Mathlib's `Fact (Nat.Prime 7)`.
  probe (mkApp (mkConst ``ZMod) (mkNatLit 7))
  -- A concrete ring with zero divisors.
  let zmod := mkApp (mkConst ``ZMod) (mkNatLit 3)
  probe (mkApp2 (mkConst ``Prod [.zero, .zero]) zmod zmod)
  -- An arbitrary characteristic-three ring, with no domain assumption.
  withLocalDeclD `R (mkSort (.succ .zero)) fun r => do
  withLocalDecl `ring .instImplicit (mkApp (mkConst ``CommRing [.zero]) r) fun _ => do
    let charTy ← mkAppOptM ``CharP #[r, none, mkNatLit 3]
    withLocalDecl `char .instImplicit charTy fun _ => do
      probe r
  logInfo "prime-characteristic rings without domain evidence decline with a reason"

/-- info: a cached domain decline does not outlive a local domain instance -/
#guard_msgs in
run_meta do
  withLocalDeclD `R (mkSort (.succ .zero)) fun r => do
  withLocalDecl `ring .instImplicit (mkApp (mkConst ``CommRing [.zero]) r) fun _ => do
    let charTy ← mkAppOptM ``CharP #[r, none, mkNatLit 3]
    withLocalDecl `char .instImplicit charTy fun _ => do
    withLocalDeclD `x r fun x => do
      let domainTy ← mkAppOptM ``IsDomain #[r, none]
      -- One session: the decline is cached before the domain instance is in scope.
      let (before, after) ← Hex.Reflect.run do
        let before ← ringBatch #[x]
        let after ← withLocalDecl `domain .instImplicit domainTy fun _ => do
          match ← ringBatch #[x] with
          | .success b _ => return b.entries.map (·.conversion.provider.id)
          | o => throwError "no selection with the domain instance: {o.toMessageData (fun _ => "batch")}"
        return (before, after)
      let .declined (.providerCondition id message) _ := before
        | throwError "expected missing domain evidence first"
      unless id == HexReflectTheory.residueCoefficientsId &&
          message == "residue coefficients require Mathlib IsDomain evidence" do
        throwError "wrong decline: {message}"
      unless after == #[HexReflectTheory.residueCoefficientsId] do
        throwError "wrong provider after the domain instance"
  logInfo "a cached domain decline does not outlive a local domain instance"

end Hex.ReflectResidueDeclineConformance
