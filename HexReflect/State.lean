/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflect.Provider
public import Std.Data.HashMap

public section

/-!
The invocation-local session state.

The state stores the growing or sealed atom environment, the selected
`Lean.Meta.Sym.Arith` classification identity of each active view, the
reflected-view and converted-value caches, provider selections, conditions,
budgets, and the structured declines and failures raised so far. It does not
copy `Lean.Meta.Sym.Arith.State`: a view records the classification identity,
and the cached operation expressions stay authoritative in `SymM`.

A session belongs to one tactic invocation or one programmatic batch. It may
contain free variables valid only in the current local context and is never
stored in a process-global cache.
-/

namespace Hex.Reflect

open Lean Meta Sym

/-- Canonical-expression identity to atom index. -/
abbrev AtomMap := Std.HashMap ExprPtr Nat

/-- The atom environment: growing while a batch is reified, sealed at a fixed
size afterwards. Allocation is available only in the growing form, so illegal
post-sealing allocation is not represented by an unchecked Boolean. -/
inductive Vars where
  | growing (atoms : Array Expr) (index : AtomMap)
  | sealed (n : Nat) (atoms : Array Expr) (size_eq : atoms.size = n)

namespace Vars

/-- The ordered atom array of either form. -/
def atoms : Vars → Array Expr
  | .growing atoms _ => atoms
  | .sealed _ atoms _ => atoms

end Vars

/-- A sealed environment: the fixed size, the ordered atom array, the seal
count used by conversion cache keys, and a name drawn fresh from the name
generator when the session sealed, so seals of different sessions never
coincide. Values are produced only by sealing a session; a conversion checks
that the value it receives is the session's own. -/
structure Sealed where private mk ::
  /-- The number of atoms. -/
  n : Nat
  /-- The atoms, in allocation order. -/
  atoms : Array Expr
  /-- The atom array has `n` entries. -/
  size_eq : atoms.size = n
  /-- The session's seal count when this value was sealed. -/
  epoch : Nat
  /-- The fresh name drawn when the session sealed. -/
  id : Name

/-- The atom at a sealed index. -/
def Sealed.atom (s : Sealed) (i : Fin s.n) : Expr :=
  s.atoms[i.val]'(by rw [s.size_eq]; exact i.isLt)

/-- The identity of a reflected view: canonical source, canonical carrier,
requested view, classification identity, and the exact structure
instances. -/
structure ViewKey where
  /-- The canonical source expression. -/
  source : Expr
  /-- The canonical carrier. -/
  carrier : Expr
  /-- The requested view. -/
  view : RequestedView
  /-- The `Lean.Meta.Sym.Arith` classification identity. -/
  structureId : Nat
  /-- The exact structure instances of the classification. -/
  instances : Array Expr

namespace ViewKey

/-- Semantic fields are compared first, then canonical expression identity of
the carrier and instances, then of the source. -/
def agrees (a b : ViewKey) : Bool :=
  a.view == b.view && a.structureId == b.structureId &&
    a.instances.size == b.instances.size && isSameExpr a.carrier b.carrier &&
    (a.instances.zip b.instances).all (fun (x, y) => isSameExpr x y) &&
    isSameExpr a.source b.source

end ViewKey

/-- A reified commutative-ring input. -/
structure ReifiedRing where
  /-- The view identity. -/
  key : ViewKey
  /-- The canonical source expression. -/
  source : Expr
  /-- The canonical carrier. -/
  carrier : Expr
  /-- The `Lean.Meta.Sym.Arith` classification identity. -/
  ringId : Nat
  /-- The exact `IsCharP` evidence and characteristic, when Lean found them. -/
  charInst? : Option (Expr × Nat)
  /-- The reflected ring expression, over the session's atoms. -/
  expr : RingExpr
  /-- The name of the session that reified it, whose atoms its variables index. -/
  session : Name

/-- A reified commutative-semiring input. It retains its reflected expression
for future consumers and claims no polynomial conversion. -/
structure ReifiedSemiring where
  /-- The view identity. -/
  key : ViewKey
  /-- The canonical source expression. -/
  source : Expr
  /-- The canonical carrier. -/
  carrier : Expr
  /-- The `Lean.Meta.Sym.Arith` classification identity. -/
  semiringId : Nat
  /-- The reflected semiring expression, over the session's atoms. -/
  expr : Lean.Meta.Sym.Arith.SemiringExpr
  /-- The name of the session that reified it, whose atoms its variables index. -/
  session : Name

/-- A sealed semiring input: the reflected expression against a sealed atom
array. -/
structure SealedSemiring where
  /-- The reified input. -/
  reflected : ReifiedSemiring
  /-- The sealed environment its variables index. -/
  sealed : Sealed

/-- A requested target monomial order together with its quotation. -/
structure MonoOrder where
  /-- A label for the order. Conversion identity uses the quoted comparator,
  not this name. -/
  name : Name
  /-- The comparator at each number of variables. -/
  cmp : (n : Nat) → Mono n → Mono n → Ordering
  /-- The comparator is transitive. -/
  transCmp : ∀ n, Std.TransCmp (cmp n)
  /-- The comparator returns `.eq` exactly on equal monomials. -/
  lawfulEqCmp : ∀ n, Std.LawfulEqCmp (cmp n)
  /-- The quoted comparator at a given number of variables. -/
  quoteCmp : Nat → Expr
  /-- The quoted `Std.TransCmp` instance at a given number of variables. -/
  quoteTransCmp : Nat → Expr
  /-- The quoted `Std.LawfulEqCmp` instance at a given number of variables. -/
  quoteLawfulEqCmp : Nat → Expr

attribute [instance] MonoOrder.transCmp MonoOrder.lawfulEqCmp

namespace MonoOrder

private def mkAtSize (name : Name) (n : Nat) : Expr :=
  mkApp (mkConst name) (mkNatLit n)

/-- Lexicographic order. -/
def lex : MonoOrder where
  name := ``Hex.Mono.lex
  cmp _ := Mono.lex
  transCmp _ := inferInstance
  lawfulEqCmp _ := inferInstance
  quoteCmp := mkAtSize ``Hex.Mono.lex
  quoteTransCmp := mkAtSize ``Hex.Mono.instLexTransCmp
  quoteLawfulEqCmp := mkAtSize ``Hex.Mono.instLexLawfulEqCmp

/-- Graded lexicographic order. -/
def grlex : MonoOrder where
  name := ``Hex.Mono.grlex
  cmp _ := Mono.grlex
  transCmp _ := inferInstance
  lawfulEqCmp _ := inferInstance
  quoteCmp := mkAtSize ``Hex.Mono.grlex
  quoteTransCmp := mkAtSize ``Hex.Mono.instGrlexTransCmp
  quoteLawfulEqCmp := mkAtSize ``Hex.Mono.instGrlexLawfulEqCmp

/-- Graded reverse lexicographic order. -/
def grevlex : MonoOrder where
  name := ``Hex.Mono.grevlex
  cmp _ := Mono.grevlex
  transCmp _ := inferInstance
  lawfulEqCmp _ := inferInstance
  quoteCmp := mkAtSize ``Hex.Mono.grevlex
  quoteTransCmp := mkAtSize ``Hex.Mono.instGrevlexTransCmp
  quoteLawfulEqCmp := mkAtSize ``Hex.Mono.instGrevlexLawfulEqCmp

end MonoOrder

/-- The identity of a conversion: the reflected view, the sealed environment
and its size, the characteristic and its exact evidence, the coefficient
provider with its quoted coefficient type, instances, coefficient map,
interpretation and auxiliary instances, and the quoted target comparator at
the sealed size. -/
structure ConversionKey where
  /-- The reflected view. -/
  reflected : ViewKey
  /-- The seal count of the sealed environment. -/
  epoch : Nat
  /-- The size of the sealed environment. -/
  n : Nat
  /-- The characteristic used by normalization, if any. -/
  char? : Option Nat
  /-- The exact characteristic evidence, if any. -/
  charInst? : Option Expr
  /-- The coefficient provider. -/
  provider : ProviderId
  /-- The quoted coefficient type. -/
  coeffType : Expr
  /-- The quoted `Zero`, `Add`, `BEq`, and `LawfulBEq` instances. -/
  coeffInstances : Array Expr
  /-- The quoted coefficient map `Int → C`. -/
  ofInt : Expr
  /-- The quoted interpretation `C → α`. -/
  interp : Expr
  /-- The provider's auxiliary instances, returned with the conversion. -/
  auxInstances : Array Expr
  /-- The quoted comparator at size `n`. -/
  cmp : Expr

namespace ConversionKey

private def sameOptExpr : Option Expr → Option Expr → Bool
  | none, none => true
  | some a, some b => isSameExpr a b
  | _, _ => false

/-- Semantic fields are compared first, then canonical expression identity for
the classified fields, then structural equality for the quoted provider and
comparator data, which is not canonicalized. -/
def agrees (a b : ConversionKey) : Bool :=
  a.epoch == b.epoch && a.n == b.n && a.char? == b.char? && a.provider == b.provider &&
    a.reflected.agrees b.reflected && sameOptExpr a.charInst? b.charInst? &&
    a.coeffType == b.coeffType && a.coeffInstances == b.coeffInstances &&
    a.ofInt == b.ofInt && a.interp == b.interp && a.auxInstances == b.auxInstances &&
    a.cmp == b.cmp

end ConversionKey

/-- A converted input: the reflected source, the sealed environment, the
characteristic choice, the coefficient provider, the target order, the
integer-coefficient term list, and the consumed budget. -/
structure Conversion where
  /-- The conversion identity. -/
  key : ConversionKey
  /-- The reified source. -/
  reflected : ReifiedRing
  /-- The sealed environment. -/
  sealed : Sealed
  /-- The coefficient provider. -/
  provider : CoeffProvider
  /-- The target monomial order. -/
  order : MonoOrder
  /-- The normalized Grind polynomial, whose variables are the sealed atoms. -/
  normal : Lean.Grind.CommRing.Poly
  /-- The integer-coefficient terms of the normalized polynomial. -/
  terms : List (Mono sealed.n × Int)
  /-- The budget recorded when the conversion was first built. A cache hit
  returns this record unchanged; the current request's usage is the one its
  outcome reports. -/
  usage : BudgetUsage

/-- The executable polynomial with integer coefficients under the requested
order. -/
def Conversion.poly (c : Conversion) : MvPoly c.sealed.n Int (c.order.cmp c.sealed.n) :=
  ofIntTerms id c.terms

/-- The characteristic used by normalization, if any. -/
def Conversion.char? (c : Conversion) : Option Nat :=
  c.key.char?

/-- The identity of a provider selection. -/
structure ProviderKey where
  /-- The requested capability. -/
  capability : Capability
  /-- The canonical carrier. -/
  carrier : Expr
  /-- The `Lean.Meta.Sym.Arith` classification identity. -/
  structureId : Nat
  /-- The exact structure instances of the classification. -/
  instances : Array Expr
  /-- The local instances in scope at selection, in order, as class name and
  instance expression: a recognizer may synthesize evidence, such as a Mathlib
  `IsDomain` instance, that one of them supplies. -/
  localInstances : Array (Name × Expr) := #[]

/-- Semantic fields are compared first, then canonical expression identity. -/
def ProviderKey.agrees (a b : ProviderKey) : Bool :=
  a.capability == b.capability && a.structureId == b.structureId &&
    a.instances.size == b.instances.size && a.localInstances.size == b.localInstances.size &&
    (a.localInstances.zip b.localInstances).all (fun ((n, x), (m, y)) => n == m && x.equal y) &&
    isSameExpr a.carrier b.carrier &&
    (a.instances.zip b.instances).all fun (x, y) => isSameExpr x y

/-- Positions of cache entries, bucketed by canonical source identity, so a
lookup compares only the entries for the same source expression. -/
abbrev SourceIndex := Std.HashMap ExprPtr (Array Nat)

/-- Record that the entry at `i` has canonical source `e`. -/
def SourceIndex.record (ix : SourceIndex) (e : Expr) (i : Nat) : SourceIndex :=
  ix.alter { expr := e } fun is? => some ((is?.getD #[]).push i)

/-- The first entry of `xs` with canonical source `e` satisfying `p`. -/
def SourceIndex.find? {α : Type} (ix : SourceIndex) (xs : Array α) (e : Expr) (p : α → Bool) :
    Option α :=
  (ix.getD { expr := e } #[]).findSome? fun i => xs[i]?.filter p

/-- Reflected-view caches, one per requested view, in insertion order. -/
structure ViewCache where
  /-- Reified commutative-ring inputs. -/
  ring : Array ReifiedRing := #[]
  /-- Positions in `ring`, by canonical source. -/
  ringIndex : SourceIndex := {}
  /-- Reified commutative-semiring inputs. -/
  semiring : Array ReifiedSemiring := #[]
  /-- Positions in `semiring`, by canonical source. -/
  semiringIndex : SourceIndex := {}

/-- Converted-value cache, in insertion order. -/
structure ConversionCache where
  /-- The cached conversions. -/
  entries : Array Conversion := #[]
  /-- Positions in `entries`, by canonical source of the reflected input. -/
  index : SourceIndex := {}

/-- Number of cached conversions. -/
def ConversionCache.size (c : ConversionCache) : Nat := c.entries.size

/-- Provider-selection cache. -/
abbrev ProviderCache := Array (ProviderKey × ProviderOutcome Evidence)

/-- The session state. -/
structure State where
  /-- The atom environment. -/
  vars : Vars := .growing #[] {}
  /-- Reflected-view caches. -/
  views : ViewCache := {}
  /-- Converted-value cache. -/
  converted : ConversionCache := {}
  /-- Provider-selection cache. -/
  providers : ProviderCache := #[]
  /-- The conditions recorded so far, deduplicated. -/
  conditions : Conditions := {}
  /-- The session's limits and the largest amounts charged. -/
  budget : BudgetState
  /-- The largest amounts charged by the innermost running entry point; the
  session's own record is `budget.consumed`. -/
  requestUsage : BudgetUsage := Budget.zero
  /-- Every decline recorded so far, in order. -/
  declines : Array Decline := #[]
  /-- Every failure recorded so far, in order. -/
  failures : Array Failure := #[]
  /-- Number of seal operations so far; the next sealed identity. -/
  sealEpoch : Nat := 0
  /-- The fresh name of the current seal. -/
  sealId : Name := .anonymous
  /-- The session's name, drawn from the name generator at its first
  reification. -/
  session : Name := .anonymous
  /-- The decline that caused the exception currently propagating. -/
  pendingDecline : Option Decline := none
  /-- The failure that caused the exception currently propagating. -/
  pendingFailure : Option Failure := none

/-- A fresh state against the given limits. -/
def State.init (limits : Budget) : State :=
  { budget := BudgetState.ofBudget limits }

namespace State

/-- Seal the environment at its current size under the fresh name `id`, or
return the existing sealed identity. -/
def sealVars (s : State) (id : Name) : State × Sealed :=
  match s.vars with
  | .growing atoms _ =>
    let epoch := s.sealEpoch + 1
    ({ s with vars := .sealed atoms.size atoms rfl, sealEpoch := epoch, sealId := id },
      { n := atoms.size, atoms := atoms, size_eq := rfl, epoch := epoch, id := id })
  | .sealed n atoms h =>
    (s, { n := n, atoms := atoms, size_eq := h, epoch := s.sealEpoch, id := s.sealId })

/-- Whether a sealed value is this session's current sealed environment. -/
def owns (s : State) (sealed : Sealed) : Bool :=
  match s.vars with
  | .growing .. => false
  | .sealed n atoms _ =>
    sealed.id == s.sealId && sealed.epoch == s.sealEpoch && sealed.n == n &&
      sealed.atoms.size == atoms.size &&
      (sealed.atoms.zip atoms).all fun (x, y) => isSameExpr x y

end State

end Hex.Reflect
