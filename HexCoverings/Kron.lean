/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Chain

@[expose] public section

/-!
Subresultant-chain certificates checked on integers (Kronecker substitution).

`check` accepts the same certificates as `Hex.Coverings.Chain.check`, and evaluates the
identities at a point instead of in packed monomials. A `Point` maps the listed variables to
`2^(W · b₀ ⋯ b_{j-1})` (mixed radix, `bⱼ` the radices) and every other variable to `1`. Each
coefficient polynomial becomes one integer (`ev`), the pseudo-remainder is computed over `ℤ`
with the generic `premWith`, and every identity is a list of integer equalities. Integer
multiplication is a single GMP operation, so this is fast when the integers are small, that
is, for dense pairs in few variables of low degree. `pointFor` lists the variables in
decreasing order, so that the terms of a canonical (lexicographically decreasing) list come in
decreasing place, and `ev` merges adjacent terms with shifts relative to the smaller place.

The evaluation is injective on polynomials in the listed variables of degree below the radix
in each and with `ℓ¹` norm below `2^(W-1)` (balanced base-`2^W` digits). Before comparing the
two sides of each identity, `check` bounds their degrees and norms from those of the listed
polynomials (`nrm`, `deg`), with `‖prem(a, b)‖ ≤ ‖a‖ (‖lc b‖ + ‖b‖)^(δ+1)` for the
pseudo-remainder, and refuses the certificate unless both stay in range (`inBox`, `inNorm`).
-/

namespace Hex.Coverings.Chain.Kron

open Hex Hex.RealFormula

/-- The evaluation point. `vars` lists pairs `(variable, radix)`; the `j`-th listed variable
maps to `2^(W · b₀ ⋯ b_{j-1})`, with `b` the radices, and every other variable to `1`. -/
structure Point where
  /-- The width of a balanced base-`2^W` digit. `check` compares integer evaluations after
  checking that the listed variables are distinct and the evaluation size is capped
  (`Point.ok`), that the term lists are canonical and use only listed variables (`fits`), and
  that the degree and coefficient-norm bounds of both sides of each identity fit the encoding
  (`inBox`, `inNorm`). -/
  W : Nat
  /-- The listed pairs `(variable, radix)`, least significant first: the `j`-th variable maps to
  `2^(W · b₀ ⋯ b_{j-1})`. -/
  vars : List (Nat × Nat)
  deriving Repr, Inhabited, DecidableEq

/-- The listed variables. -/
def Point.listed (pt : Point) : List Nat := pt.vars.map Prod.fst

/-- The mixed-radix number with digits `e[v]` for the listed `(v, b)`:
`e[v₀] + b₀ · (e[v₁] + b₁ · ⋯)`. -/
def place : List (Nat × Nat) → List Nat → Nat
  | [], _ => 0
  | vb :: vs, e => e.getD vb.1 0 + vb.2 * place vs e

/-- `v · 2^s`, by a shift of the magnitude. -/
def shiftI (v : Int) (s : Nat) : Int :=
  match v with
  | .ofNat n => .ofNat (Nat.shiftLeft n s)
  | .negSucc n => .negSucc (Nat.shiftLeft (n + 1) s - 1)

/-- The terms of `c` as pairs `(place, coefficient)`, standing for `coefficient · 2^(W · place)`. -/
def places (pt : Point) : KPoly → List (Nat × Int)
  | [] => []
  | t :: ts => (place pt.vars t.1, t.2) :: places pt ts

/-- Combine adjacent pairs `(p, a), (q, b)` into `(min p q, a · 2^(W(p - min)) + b · 2^(W(q - min)))`.
Terms come in decreasing order of place, so each result is as wide as the span of its places
rather than the largest place. -/
def mergeRound (W : Nat) : List (Nat × Int) → List (Nat × Int)
  | (p, a) :: (q, b) :: r =>
    let m := min p q
    (m, Int.add (shiftI a (W * (p - m))) (shiftI b (W * (q - m)))) :: mergeRound W r
  | l => l

/-- Merge rounds until at most one pair is left. -/
def mergeAll (W : Nat) : Nat → List (Nat × Int) → List (Nat × Int)
  | 0, l => l
  | n + 1, l => if l.length ≤ 1 then l else mergeAll W n (mergeRound W l)

/-- The value of a kernel list at the point: `Σ coefficient · 2^(W · place)`, by balanced
merging of its terms. -/
def ev (pt : Point) (c : KPoly) : Int :=
  (mergeAll pt.W 64 (places pt c)).foldl (fun a t => Int.add a (shiftI t.2 (pt.W * t.1))) 0

/-- `c ^ n`, through `Nat.pow` on the absolute value, which the kernel and compiled code
evaluate by GMP. -/
def powI (c : Int) (n : Nat) : Int :=
  match c with
  | .ofNat m => .ofNat (Nat.pow m n)
  | .negSucc m =>
    if Nat.beq (n % 2) 0 then .ofNat (Nat.pow (m + 1) n) else Int.neg (.ofNat (Nat.pow (m + 1) n))

/-- `(-1)^n`. -/
def sgnI (n : Nat) : Int := if n % 2 == 0 then 1 else -1

/-- The pseudo-remainder over `ℤ`, as `Hex.Coverings.Chain.prem`. -/
def premZ (a b : List Int) : List Int :=
  premWith 0 Int.add Int.mul Int.neg b (b.getLastD 0) (a.length - b.length + 1) a

/-- Every entry is zero. -/
def zeroI : List Int → Bool
  | [] => true
  | x :: xs => decide (x = 0) && zeroI xs

/-- Coefficientwise equality, missing entries read as zero. -/
def eqI : List Int → List Int → Bool
  | [], b => zeroI b
  | x :: xs, [] => decide (x = 0) && zeroI xs
  | x :: xs, y :: ys => decide (x = y) && eqI xs ys

/-! # Bounds -/

/-- The `ℓ¹` norm of a kernel list: the sum of the absolute values of its coefficients. -/
def nrm : KPoly → Nat
  | [] => 0
  | t :: ts => t.2.natAbs + nrm ts

/-- The sum of `nrm` over a list. -/
def nrmL : List KPoly → Nat
  | [] => 0
  | c :: cs => nrm c + nrmL cs

/-- The degree in the variable `v` of a term list. -/
def deg (v : Nat) : KPoly → Nat
  | [] => 0
  | t :: ts => max (t.1.getD v 0) (deg v ts)

/-- The largest `deg` over a list. -/
def degL (v : Nat) : List KPoly → Nat
  | [] => 0
  | c :: cs => max (deg v c) (degL v cs)

/-- A canonical kernel list in `k` variables in which only the listed variables occur. -/
def fits (k : Nat) (vars : List Nat) (c : KPoly) : Bool :=
  MvPoly.Kernel.isCanonical k c &&
    c.all fun t => (List.range k).all fun i => vars.contains i || t.1.getD i 0 == 0

/-- The size in bits of the integers `check` computes at `pt`: `W` times the product of the
radices. -/
def Point.bits (pt : Point) : Nat := pt.W * (pt.vars.map Prod.snd).foldl (· * ·) 1

/-- The largest `Point.bits` `check` accepts, so that a supplied point cannot make the kernel
build integers it cannot hold. -/
def maxBits : Nat := 2 ^ 32

/-- The listed variables are distinct, and the integers have at most `maxBits` bits. -/
def Point.ok (pt : Point) : Bool := decide pt.listed.Nodup && Nat.ble pt.bits maxBits

/-- Both sides of an identity, of degree at most `d v` in each listed variable `v`, lie in the
box where the evaluation is injective. -/
def inBox (pt : Point) (d : Nat → Nat) : Bool := pt.vars.all fun vb => Nat.blt (d vb.1) vb.2

/-- Both sides of an identity, of total norm at most `n`, have balanced base-`2^W` digits. -/
def inNorm (pt : Point) (n : Nat) : Bool := Nat.blt (2 * n).log2 pt.W

/-! # The check -/

/-- Walk the later steps, as `Hex.Coverings.Chain.walk`. `Lp`, `Lc` and `hv` are the kernel
lists of the state, `P`, `C` and `H` their values at the point. -/
def walk (k : Nat) (pt : Point) :
    List KPoly → List KPoly → KPoly → List Int → List Int → Int → List Step → Option KPoly
  | _, _, _, _, _, _, [] => none
  | Lp, Lc, hv, P, C, H, s :: rest =>
    let δ := Lp.length - Lc.length
    let lc := Lc.getLastD []
    if !(fits k pt.listed s.h &&
        inBox pt (fun v => max (deg v s.h + (δ - 1) * deg v hv) (δ * deg v lc)) &&
        inNorm pt (nrm s.h * nrm hv ^ (δ - 1) + nrm lc ^ δ) &&
        decide (Int.mul (ev pt s.h) (powI H (δ - 1)) = powI (C.getLastD 0) δ)) then none
    else if Lc.length == 1 then (if rest.isEmpty && s.next.isEmpty then some s.h else none)
    else
      let lp := Lp.getLastD []
      if !(s.next.all (fits k pt.listed) && Nat.blt s.next.length Lc.length &&
          (s.next.isEmpty || !(s.next.getLastD []).isEmpty) &&
          inBox pt (fun v => max (degL v Lp + (δ + 1) * degL v Lc)
            (deg v lp + δ * deg v hv + degL v s.next)) &&
          inNorm pt (nrmL Lp * (nrm lc + nrmL Lc) ^ (δ + 1) +
            nrm lp * nrm hv ^ δ * nrmL s.next)) then none
      else
        let N := s.next.map (ev pt)
        let D := Int.mul (sgnI (δ + 1)) (Int.mul (P.getLastD 0) (powI H δ))
        if !eqI (premZ P C) (N.map (Int.mul D)) then none
        else if s.next.isEmpty then (if rest.isEmpty then some [] else none)
        else walk k pt Lc s.next s.h C N (ev pt s.h) rest

/-- Check a certificate for `Res(f, g)` at the point `pt`, as `Hex.Coverings.Chain.check`.

A point other than `pointFor`'s is accepted whenever the identities fit it: soundness does not
depend on the point, and a wider one only widens the integers. On `f = x¹⁶ + y·x + z` and
`g = (y + z + 1)·x² + x + 1`, compiled `check` takes 1.4 ms at `pointFor`'s point (63580 bits)
and 487 s at a point of `2^32` bits (`maxBits`). Comparing the point with `pointFor` here would
cost 20–70% of the kernel check of every corpus witness, so the tactics compare it compiled,
before the proof term is built (`Hex.Coverings.Chain.Witness.canonical`). -/
def check (k : Nat) (pt : Point) (f g : List KPoly) (c : Cert) : Option KPoly :=
  let δ := f.length - g.length
  let lg := g.getLastD []
  if !(pt.ok && f.all (fits k pt.listed) && g.all (fits k pt.listed) &&
      fits k pt.listed c.h₂ && Nat.blt 1 g.length && Nat.ble g.length f.length &&
      !(f.getLastD []).isEmpty && !lg.isEmpty &&
      inBox pt (fun v => max (deg v c.h₂) (δ * deg v lg)) &&
      inNorm pt (nrm c.h₂ + nrm lg ^ δ) &&
      c.g₃.all (fits k pt.listed) && Nat.blt c.g₃.length g.length &&
      (c.g₃.isEmpty || !(c.g₃.getLastD []).isEmpty) &&
      inBox pt (fun v => max (degL v f + (δ + 1) * degL v g) (degL v c.g₃)) &&
      inNorm pt (nrmL f * (nrm lg + nrmL g) ^ (δ + 1) + nrmL c.g₃)) then none
  else
    let F := f.map (ev pt)
    let G := g.map (ev pt)
    let N := c.g₃.map (ev pt)
    if !(decide (ev pt c.h₂ = powI (G.getLastD 0) δ) &&
        eqI (premZ F G) (N.map (Int.mul (sgnI (δ + 1))))) then none
    else if c.g₃.isEmpty then (if c.steps.isEmpty then some [] else none)
    else walk k pt g c.g₃ c.h₂ G N (ev pt c.h₂) c.steps

/-! # Producer -/

/-- The point for a certificate of `Res(f, g)`: each variable that occurs, in decreasing order,
with a radix above its degree in every identity `check` compares, and `W` above the bit length
of twice the norm bound of each. The same bounds as `check`, computed once. -/
def pointFor (k : Nat) (f g : List KPoly) (c : Cert) : Point :=
  let chain := [f, g, c.g₃] ++ c.steps.map (·.next)
  let hs := c.h₂ :: c.steps.map (·.h)
  let δs := (chain.zip (chain.drop 1)).map fun (p, q) => p.length - q.length
  let lead (i : Nat) := (chain.getD i []).getLastD []
  -- the state of identity `i`: `(Lp, Lc, hv)`, `hv` absent for the first
  let prev (i : Nat) : Option KPoly := if i == 0 then none else some (hs.getD (i - 1) [])
  -- `prem(chain[i], chain[i+1]) = D · chain[i+2]`, skipped after a constant as by `walk`, and
  -- `h_i · hv^(δ-1) = lc(chain[i+1])^δ`
  let prems := (List.range (chain.length - 2)).filter fun i => (chain.getD (i + 1) []).length != 1
  let scales := List.range hs.length
  let degPrem (v i : Nat) :=
    let δ := δs.getD i 0
    let dD := match prev i with
      | none => 0
      | some hv => deg v (lead i) + δ * deg v hv
    max (degL v (chain.getD i []) + (δ + 1) * degL v (chain.getD (i + 1) []))
      (dD + degL v (chain.getD (i + 2) []))
  let degScale (v i : Nat) :=
    let δ := δs.getD i 0
    let dh := match prev i with
      | none => 0
      | some hv => (δ - 1) * deg v hv
    max (deg v (hs.getD i []) + dh) (δ * deg v (lead (i + 1)))
  let nrmPrem (i : Nat) :=
    let δ := δs.getD i 0
    let nD := match prev i with
      | none => 1
      | some hv => nrm (lead i) * nrm hv ^ δ
    nrmL (chain.getD i []) * (nrm (lead (i + 1)) + nrmL (chain.getD (i + 1) [])) ^ (δ + 1) +
      nD * nrmL (chain.getD (i + 2) [])
  let nrmScale (i : Nat) :=
    let δ := δs.getD i 0
    let nh := match prev i with
      | none => 1
      | some hv => nrm hv ^ (δ - 1)
    nrm (hs.getD i []) * nh + nrm (lead (i + 1)) ^ δ
  let radix (v : Nat) :=
    max ((prems.map (degPrem v)).foldl max 0) ((scales.map (degScale v)).foldl max 0) + 1
  let n := max ((prems.map nrmPrem).foldl max 0) ((scales.map nrmScale).foldl max 0)
  { W := (2 * n).log2 + 1,
    vars := ((List.range k).reverse.map fun v => (v, radix v)).filter (1 < ·.2) }

/-! # Interruptible checks

Compiled twins of `walk` and `check` in a monad, running `tick` before each step, each round of
a pseudo-division, each coefficient product in it or in the scaled next remainder, and each
evaluation of a coefficient list at the point. A step's scalar identity (one evaluation, two
powers and a product) runs between two ticks. With
`tick := pure ()` in `Id` each is its pure form (`checkM_id`), so the kernel reduces the pure
forms, unchanged. -/

section Ticked

variable {m : Type → Type} [Monad m] (tick : m Unit)

/-- `premZ`, running `tick` before each round and each coefficient product. -/
def premZM (a b : List Int) : m (List Int) :=
  premWithM tick 0 Int.add (fun x y => do tick; return Int.mul x y) Int.neg b (b.getLastD 0)
    (a.length - b.length + 1) a

/-- `L.map (ev pt)`, running `tick` before each evaluation. -/
def evsM (pt : Point) (L : List KPoly) : m (List Int) :=
  L.mapM fun c => do tick; return ev pt c

/-- `walk`, running `tick` before each step, each product scaling the next remainder and through
`premZM` and `evsM`. -/
def walkM (k : Nat) (pt : Point) :
    List KPoly → List KPoly → KPoly → List Int → List Int → Int → List Step → m (Option KPoly)
  | _, _, _, _, _, _, [] => pure none
  | Lp, Lc, hv, P, C, H, s :: rest => do
    tick
    let δ := Lp.length - Lc.length
    let lc := Lc.getLastD []
    if !(fits k pt.listed s.h &&
        inBox pt (fun v => max (deg v s.h + (δ - 1) * deg v hv) (δ * deg v lc)) &&
        inNorm pt (nrm s.h * nrm hv ^ (δ - 1) + nrm lc ^ δ) &&
        decide (Int.mul (ev pt s.h) (powI H (δ - 1)) = powI (C.getLastD 0) δ)) then return none
    if Lc.length == 1 then return (if rest.isEmpty && s.next.isEmpty then some s.h else none)
    let lp := Lp.getLastD []
    if !(s.next.all (fits k pt.listed) && Nat.blt s.next.length Lc.length &&
        (s.next.isEmpty || !(s.next.getLastD []).isEmpty) &&
        inBox pt (fun v => max (degL v Lp + (δ + 1) * degL v Lc)
          (deg v lp + δ * deg v hv + degL v s.next)) &&
        inNorm pt (nrmL Lp * (nrm lc + nrmL Lc) ^ (δ + 1) +
          nrm lp * nrm hv ^ δ * nrmL s.next)) then return none
    let N ← evsM tick pt s.next
    let D := Int.mul (sgnI (δ + 1)) (Int.mul (P.getLastD 0) (powI H δ))
    if !eqI (← premZM tick P C) (← N.mapM fun n => do tick; return Int.mul D n) then return none
    if s.next.isEmpty then return (if rest.isEmpty then some [] else none)
    walkM k pt Lc s.next s.h C N (ev pt s.h) rest

/-- `check`, running `tick` first and through `premZM` and `walkM`. -/
def checkM (k : Nat) (pt : Point) (f g : List KPoly) (c : Cert) : m (Option KPoly) := do
  tick
  let δ := f.length - g.length
  let lg := g.getLastD []
  if !(pt.ok && f.all (fits k pt.listed) && g.all (fits k pt.listed) &&
      fits k pt.listed c.h₂ && Nat.blt 1 g.length && Nat.ble g.length f.length &&
      !(f.getLastD []).isEmpty && !lg.isEmpty &&
      inBox pt (fun v => max (deg v c.h₂) (δ * deg v lg)) &&
      inNorm pt (nrm c.h₂ + nrm lg ^ δ) &&
      c.g₃.all (fits k pt.listed) && Nat.blt c.g₃.length g.length &&
      (c.g₃.isEmpty || !(c.g₃.getLastD []).isEmpty) &&
      inBox pt (fun v => max (degL v f + (δ + 1) * degL v g) (degL v c.g₃)) &&
      inNorm pt (nrmL f * (nrm lg + nrmL g) ^ (δ + 1) + nrmL c.g₃)) then return none
  let F ← evsM tick pt f
  let G ← evsM tick pt g
  let N ← evsM tick pt c.g₃
  if !decide (ev pt c.h₂ = powI (G.getLastD 0) δ) then return none
  if !eqI (← premZM tick F G) (N.map (Int.mul (sgnI (δ + 1)))) then return none
  if c.g₃.isEmpty then return (if c.steps.isEmpty then some [] else none)
  walkM tick k pt g c.g₃ c.h₂ G N (ev pt c.h₂) c.steps

end Ticked

/-- With `tick := pure ()` in `Id`, `premZM` is `premZ`. -/
theorem premZM_id (a b : List Int) : Id.run (premZM (pure ()) a b) = premZ a b :=
  premWithM_id _ _ Int.mul _ (fun _ _ => rfl) _ _ _ _ _

/-- With `tick := pure ()` in `Id`, `evsM pt L` is `L.map (ev pt)`. -/
theorem evsM_id (pt : Point) (L : List KPoly) : Id.run (evsM (pure ()) pt L) = L.map (ev pt) := by
  simp only [evsM, idRun_mapM]; rfl

/-- With `tick := pure ()` in `Id`, `walkM` is `walk`. -/
theorem walkM_id (k : Nat) (pt : Point) (steps : List Step) (Lp Lc : List KPoly) (hv : KPoly)
    (P C : List Int) (H : Int) :
    Id.run (walkM (pure ()) k pt Lp Lc hv P C H steps) = walk k pt Lp Lc hv P C H steps := by
  induction steps generalizing Lp Lc hv P C H with
  | nil => rfl
  | cons s rest ih =>
    simp only [walkM, walk, Id.run_bind, Id.run_pure, idRun_ite, idRun_mapM, premZM_id, evsM_id, ih]

/-- With `tick := pure ()` in `Id`, `checkM` is `check`. -/
theorem checkM_id (k : Nat) (pt : Point) (f g : List KPoly) (c : Cert) :
    Id.run (checkM (pure ()) k pt f g c) = check k pt f g c := by
  simp only [checkM, check, Id.run_bind, Id.run_pure, idRun_ite, premZM_id, evsM_id, walkM_id]
  cases decide (ev pt c.h₂ = powI ((g.map (ev pt)).getLastD 0) (f.length - g.length)) <;>
    cases eqI (premZ (f.map (ev pt)) (g.map (ev pt)))
      ((c.g₃.map (ev pt)).map (Int.mul (sgnI (f.length - g.length + 1)))) <;> rfl

end Hex.Coverings.Chain.Kron
