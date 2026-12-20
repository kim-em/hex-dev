/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings

public section

/-!
Kernel cost of candidate replay encodings from Vasily Ilin's
`Vilin97/breden-swift-hohenberg-lean` against the raw-list encoding of the
coverings checker, at certificate sizes.

Each case is a closed Boolean check whose `= true` theorem is type-checked by
the kernel; the two arms of a case decide the same mathematical statement.

* `packed`: a dense integer polynomial product `p * q = r`. Raw-list arm:
  `List Int` literals and a structural convolution. Packed arm: signed
  fixed-width coefficients in one `Nat`, decoded by index as
  `(code >>> (w * k)) % 2 ^ w - 2 ^ (w - 1)`.
* `scale`: signs of an integer polynomial at dyadic points by homogenized
  Horner. Raw-list arm: each point `n / 2 ^ k` with its own precision. Shared
  arm: one power-of-two scale for every point, its powers computed once.
* `fin`: `n` per-index comparisons. Raw-list arm: `List.all` over the data.
  `Fin` arm: `∀ i : Fin n, P i` closed by `decide`, reading array literals.
* `reuse`: `K` product identities `c · q = d · ∏ fᵢ ^ eᵢ` sharing their
  factors, as in `Cert.Prod.check`. Raw-list arm: the product expression is
  passed to every identity (the kernel may cache its reduction within the
  declaration). Supplied arm: the product is a literal, checked once by
  equality and reused.

Usage: `hexcoverings_encoding_bench [trials]`, pinned to one CPU with
`taskset`. Trials alternate the arm order `AB`/`BA`; every completed sample is
printed.
-/

open Lean Meta Elab Hex

namespace Hex.Coverings.EncodingBench

/-! # Raw-list arithmetic -/

/-- Coefficientwise sum of dense coefficient lists. -/
def addL : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q

/-- Dense product of coefficient lists. -/
def mulL : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => addL (q.map (a * ·)) (0 :: mulL p q)

/-- Raw-list product identity. -/
def checkMulList (p q r : List Int) : Bool := mulL p q == r

/-! # Packed coefficients -/

/-- Coefficient `k` of a signed fixed-width packed literal. -/
def decode (w code k : Nat) : Int := ((code >>> (w * k)) % 2 ^ w : Nat) - (2 ^ (w - 1) : Nat)

/-- Structural sum `f 0 + … + f (n - 1)`. -/
def sumUp (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumUp f n + f n

/-- Every `k < n` satisfies `f k`, structurally. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allBelow f n && f n

/-- Packed product identity: coefficient `k` of `r` is the convolution of the
packed `p` and `q`, every coefficient decoded by index. -/
def checkMulPacked (w cp np cq nq cr nr : Nat) : Bool :=
  allBelow (fun k => sumUp (fun i =>
    if k - i < nq then decode w cp i * decode w cq (k - i) else 0) (min (k + 1) np) ==
      decode w cr k) nr

/-! # Dyadic signs -/

/-- Sign of `∑ aⱼ nʲ sᵈ⁻ʲ` (with `as` highest coefficient first), the
homogenized value of the polynomial at `n / s`. -/
def hornerSign (as : List Int) (n s : Int) : Int :=
  let (acc, _) := as.foldl (fun (acc, pw) a => (acc * n + a * pw, pw * s)) ((0 : Int), (1 : Int))
  if acc > 0 then 1 else if acc < 0 then -1 else 0

/-- Per-point precision: each point is `(n, k)` with value `n / 2 ^ k`. -/
def checkSignsPerPoint (as : List Int) (pts : List (Int × Nat)) (signs : List Int) : Bool :=
  (pts.zip signs).all fun ((n, k), σ) => hornerSign as n ((2 : Int) ^ k) == σ

/-- Shared scale: every point is `n / 2 ^ K`. -/
def checkSignsShared (as : List Int) (K : Nat) (pts : List Int) (signs : List Int) : Bool :=
  let s : Int := (2 : Int) ^ K
  (pts.zip signs).all fun (n, σ) => hornerSign as n s == σ

/-! # Per-index checks -/

/-- Raw-list per-index comparisons. -/
def checkLtList (xs : List (Int × Int)) : Bool := xs.all fun (a, b) => decide (a < b)

/-! # Supplied products -/

/-- The product `∏ fᵢ ^ eᵢ` in `v` variables. -/
def prodK (v : Nat) (fs : List (KPoly × Nat)) : KPoly :=
  fs.foldl (fun acc (f, e) => MvPoly.Kernel.mul acc (Cert.powK v f e)) (MvPoly.Kernel.one v)

/-- Recompute the product for every identity `c · q = d · ∏ fᵢ ^ eᵢ`. -/
def checkRecompute (v : Nat) (fs : List (KPoly × Nat)) (ids : List (Int × KPoly × Int)) : Bool :=
  ids.all fun (c, q, d) =>
    MvPoly.Kernel.beqImpl (MvPoly.Kernel.smul c q) (MvPoly.Kernel.smul d (prodK v fs))

/-- Check the supplied product once and reuse it in every identity. -/
def checkSupplied (v : Nat) (fs : List (KPoly × Nat)) (F : KPoly)
    (ids : List (Int × KPoly × Int)) : Bool :=
  MvPoly.Kernel.beqImpl (prodK v fs) F &&
    ids.all fun (c, q, d) => MvPoly.Kernel.beqImpl (MvPoly.Kernel.smul c q) (MvPoly.Kernel.smul d F)

/-! # Driver -/

/-- A deterministic generator. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A signed value of at most `bits` bits. -/
def draw (s bits : Nat) : Int × Nat :=
  let s' := lcg s
  let m : Nat := (s' / 2 ^ 11) % 2 ^ bits
  (if (s' / 2 ^ 7) % 2 = 0 then (m : Int) else -(m : Int), s')

/-- `count` signed values of at most `bits` bits. -/
def draws (s bits count : Nat) : List Int × Nat := Id.run do
  let mut s := s
  let mut out := []
  for _ in [0:count] do
    let (x, s') := draw s bits
    s := s'
    out := x :: out
  return (out.reverse, s)

/-- A case: its name, size and the two arms as theorem source (a `Bool`
check, or a proposition closed by `decide`). -/
structure Case where
  family : String
  size : String
  a : String
  b : String
  bDecide : Bool := false

/-- Signed packing of `xs` at width `w`. -/
def pack (w : Nat) (xs : List Int) : Nat :=
  xs.foldr (fun x acc => acc * 2 ^ w + (x + ((2 ^ (w - 1) : Nat) : Int)).toNat) 0

def ns := "Hex.Coverings.EncodingBench"

def packedCases : List Case := Id.run do
  let mut out := []
  let mut s := 11
  for (deg, bits) in [(4, 8), (8, 8), (16, 8), (32, 8), (8, 64), (16, 64), (32, 64)] do
    let (p, s1) := draws s bits (deg + 1)
    let (q, s2) := draws s1 bits (deg + 1)
    s := s2
    let r := mulL p q
    let rbits := 2 * bits + Nat.log2 (deg + 1) + 2
    let w := rbits + 1
    let size := s!"deg{deg}-bits{bits}"
    let srcA := s!"{ns}.checkMulList {repr p} {repr q} {repr r}"
    let srcB := s!"{ns}.checkMulPacked {w} {pack w p} {p.length} {pack w q} {q.length} {pack w r} {r.length}"
    out := out ++ [Case.mk "packed" size srcA srcB false]
  return out

def scaleCases : List Case := Id.run do
  let mut out := []
  let mut s := 23
  for (deg, m) in [(4, 4), (4, 16), (8, 4), (8, 16), (16, 16)] do
    let (as, s1) := draws s 16 (deg + 1)
    s := s1
    let mut pts : List (Int × Nat) := []
    for _ in [0:m] do
      let (n, s2) := draw s 60
      let k := (lcg s2 / 2 ^ 20) % 80
      s := lcg s2
      pts := pts ++ [(n, k)]
    let K := pts.foldl (fun acc (_, k) => max acc k) 0
    let shared := pts.map fun (n, k) => n * (2 : Int) ^ (K - k)
    let signs := pts.map fun (n, k) => hornerSign as n ((2 : Int) ^ k)
    let size := s!"deg{deg}-pts{m}"
    let srcA := s!"{ns}.checkSignsPerPoint {repr as} {repr pts} {repr signs}"
    let srcB := s!"{ns}.checkSignsShared {repr as} {K} {repr shared} {repr signs}"
    out := out ++ [Case.mk "scale" size srcA srcB false]
  return out

def finCases : List Case := Id.run do
  let mut out := []
  let mut s := 37
  for n in [16, 64, 256] do
    let (xs, s1) := draws s 40 n
    let (ds, s2) := draws s1 20 n
    s := s2
    let ys := (xs.zip ds).map fun (x, d) => x + d.natAbs + 1
    let size := s!"n{n}"
    let srcA := s!"{ns}.checkLtList {repr (xs.zip ys)}"
    let srcB := s!"∀ i : Fin {n}, (#{repr xs}).getD i.val 0 < (#{repr ys}).getD i.val 0"
    out := out ++ [Case.mk "fin" size srcA srcB true]
  return out

/-- Bivariate quadratic factors like the corpus projection factors. -/
def factor (s : Nat) : KPoly :=
  let (cs, _) := draws s 4 6
  let exps : List (List Nat) := [[0, 0], [1, 0], [0, 1], [2, 0], [1, 1], [0, 2]]
  let terms := (exps.zip cs).filter (·.2 != 0)
  terms.foldl (fun acc (e, c) => MvPoly.Kernel.add acc [(e, c)]) []

def reuseCases : List Case := Id.run do
  let mut out := []
  for (nf, K) in [(2, 4), (3, 4), (3, 16), (4, 16)] do
    let fs := (List.range nf).map fun i => (factor (101 + 17 * i), 1 + i % 2)
    let F := prodK 2 fs
    let ids := (List.range K).map fun j =>
      ((1 : Int), MvPoly.Kernel.smul ((j + 1 : Nat) : Int) F, ((j + 1 : Nat) : Int))
    let size := s!"factors{nf}-ids{K}"
    let srcA := s!"{ns}.checkRecompute 2 {repr fs} {repr ids}"
    let srcB := s!"{ns}.checkSupplied 2 {repr fs} {repr F} {repr ids}"
    out := out ++ [Case.mk "reuse" size srcA srcB false]
  return out

/-- Elaborate a term from source. -/
def elabString (env : Environment) (src : String) : IO Expr := do
  let stx ← IO.ofExcept (Parser.runParserCategory env `term src)
  let ctx : Core.Context := { fileName := "<bench>", fileMap := default, maxHeartbeats := 0 }
  let (e, _) ← (MetaM.run' (Term.TermElabM.run' (do
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e))).toIO ctx { env }
  return e

/-- Kernel nanoseconds to check the closed declaration `type := value`. -/
def kernelTime (env : Environment) (type value : Expr) (index : Nat) : IO Nat := do
  let decl := Declaration.thmDecl {
    name := Name.mkSimple s!"__encBench{index}", levelParams := [], type, value }
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"kernel rejected case {index}: {← (e.toMessageData {}).toString}"
  let t1 ← IO.monoNanosNow
  return t1 - t0

/-- The theorem `check = true` with proof `rfl`, or `P` with its `decide` proof. -/
def arm (env : Environment) (src : String) (byDecide : Bool) : IO (Expr × Expr) := do
  let e ← elabString env src
  let ctx : Core.Context := { fileName := "<bench>", fileMap := default, maxHeartbeats := 0 }
  let ((ty, pf), _) ← (MetaM.run' (do
      if byDecide then
        let pf ← mkDecideProof e
        return (e, pf)
      else
        return (← mkEq e (mkConst ``Bool.true),
          mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))).toIO ctx { env }
  return (ty, pf)

unsafe def run (args : List String) : IO UInt32 := do
  let trials := (args.findSome? String.toNat?).getD 6
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `HexCoverings.EncodingBench }] {} (loadExts := true)
  let cases := packedCases ++ scaleCases ++ finCases ++ reuseCases
  let mut built := #[]
  for c in cases do
    built := built.push (c, ← arm env c.a false, ← arm env c.b c.bDecide)
  IO.println "trial,order,family,size,arm,ns"
  let mut index := 0
  for t in [0:trials] do
    let order := if t % 2 = 0 then "AB" else "BA"
    for (c, a, b) in built do
      let arms := if t % 2 = 0 then [("A", a), ("B", b)] else [("B", b), ("A", a)]
      for (tag, (ty, pf)) in arms do
        index := index + 1
        let ns ← kernelTime env ty pf index
        IO.println s!"{t},{order},{c.family},{c.size},{tag},{ns}"
        (← IO.getStdout).flush
  return 0

end Hex.Coverings.EncodingBench

unsafe def main (args : List String) : IO UInt32 := Hex.Coverings.EncodingBench.run args
