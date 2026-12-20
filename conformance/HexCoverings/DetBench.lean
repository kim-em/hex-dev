/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings
public import HexCoverings.Corpus

public section

/-!
Kernel cost of the two projection determinants on the corpus.

For every unsatisfiable corpus case the driver exports the refutation
certificate and collects each projected family together with its level. For
every family it type-checks, in the kernel, the theorem that the Collins
projection computed with the Laplace determinant (`Poly.detSquare`) or with
fraction-free Bareiss elimination on row lists (`detRows`) equals the natively
computed projection: compiled `Cert.projection`, which reads every principal
subresultant coefficient off one Brown run (`Cert.projection_eq_impl`), checked
against the compiled Bareiss arm. The Bareiss quotients use `divExactFuel`, the
`MvPoly.divExactAux` loop made structural in a fuel bound and reading leading
terms off the increasing term lists, since the kernel does not reduce the
well-founded loop or the tree's maximum-key query. Trials
alternate the arm order `AB`/`BA`; every completed sample is printed.

Usage: `hexcoverings_det_bench [trials] [dense=d]`; `dense=d` replaces the
corpus by the projection of `dense d`. Pin the process to one CPU with
`taskset`, from the repository root. The corpus families come from the cases
whose committed fixture verdict is `unsat`; a case that no longer refutes or
exports fails the run.
-/

open Lean Meta Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Cert

namespace Hex.Coverings.DetBench

/-- `Cert.projection` with the determinant as a parameter. -/
def projectionWith (det : ∀ {size : Nat},
      SubresultantMinor.Square (RealFormula.Poly k) size → RealFormula.Poly k)
    (family : List KPoly) : List KPoly :=
  let views := family.map fun f =>
    MvPoly.toUnivariate 0 Mono.lex
      (MvPoly.rename Mono.lex (toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))
  let qs := (DensePoly.collinsProjectionWith det views).map MvPoly.Kernel.toList
  (qs.filter fun q => !q.isEmpty).eraseDups

/-- The projection with the Laplace determinant. -/
noncomputable def laplace (k : Nat) (family : List KPoly) : List KPoly :=
  projectionWith (k := k) Poly.detSquare family

/-- The exact-division loop of `divExactAux`, structurally recursive in a fuel
bound so that the kernel can evaluate it. Exhausted fuel rejects. Leading terms
are the last entries of the increasing term lists, which the kernel reduces;
`leadingTerm` goes through the tree's well-founded maximum query. -/
def divExactFuel (g : RealFormula.Poly k) : Nat → RealFormula.Poly k → RealFormula.Poly k →
    Option (RealFormula.Poly k)
  | 0, _, _ => none
  | fuel + 1, q, r =>
    match r.termsList.getLast? with
    | none => some q
    | some (mr, cr) =>
        match g.termsList.getLast? with
        | none => none
        | some (mg, cg) =>
            match Mono.div mg mr with
            | none => none
            | some mq =>
                let cq := GcdOps.exactDiv cr cg
                if cq * cg = cr then
                  let t := MvPoly.monomial mq cq
                  divExactFuel g fuel (q + t) (r - t * g)
                else
                  none

/-- Exact quotient by the fuel-bounded loop, with the library quotient as the
fallback when the loop rejects. -/
def divFuel (f g : RealFormula.Poly k) : RealFormula.Poly k :=
  match divExactFuel g (2 ^ 32) 0 f with
  | some q => q
  | none => f / g

section Rows

variable {R : Type} [Zero R] [One R] [Neg R] [Sub R] [Mul R] [DecidableEq R]

/-- Split off the first row with a nonzero leading entry, with the sign of
moving it to the front. -/
def pickPivot : List (List R) → Option (List R × List (List R) × Bool)
  | [] => none
  | r :: rs =>
    if r.headD 0 = 0 then
      (pickPivot rs).map fun (p, rest, odd) => (p, r :: rest, !odd)
    else some (r, rs, false)

/-- Fraction-free Bareiss elimination on row lists, structurally recursive in
the size: `size` rows of length `size`, previous pivot `prev`, sign `neg`. -/
def bareissRows (quot : R → R → R) : Nat → List (List R) → R → Bool → R
  | 0, _, prev, neg => if neg then -prev else prev
  | size + 1, rows, prev, neg =>
    match pickPivot rows with
    | none => 0
    | some (p, rest, odd) =>
      let a := p.headD 0
      let neg := neg != odd
      match size with
      | 0 => if neg then -a else a
      | _ + 1 =>
        bareissRows quot size (rest.map fun r =>
          List.zipWith (fun x y => quot (a * y - r.headD 0 * x) prev) p.tail r.tail) a neg

end Rows

/-- The determinant by fraction-free Bareiss elimination on row lists. -/
def detRows {size : Nat} (M : SubresultantMinor.Square (RealFormula.Poly k) size) :
    RealFormula.Poly k :=
  bareissRows divFuel size
    (List.ofFn fun i => List.ofFn (M i)) 1 false

/-- The projection with the list Bareiss determinant. -/
def bareiss (k : Nat) (family : List KPoly) : List KPoly :=
  projectionWith (k := k) detRows family

/-- Every `(level, family)` projected by a covering. -/
partial def families (k : Nat) : Cover → List (Nat × List KPoly)
  | .mk fam _ _ children _ =>
    (k, fam) :: children.flatMap fun
      | .split _ _ _ c => families (k + 1) c
      | .conflict .. => []

/-- Twice the largest degree in the main (last) variable: an upper bound on the
size of the family's subresultant coefficient matrices. -/
def maxSize (fam : List KPoly) : Nat :=
  2 * fam.foldl (fun d f => f.foldl (fun d t => max d (t.1.getLast?.getD 0)) d) 0

/-- A dense bivariate polynomial of degree `d` in the main (last) variable with
coefficients linear in the other: `∑ (b + 1 + (b % 3 - 1) x) yᵇ`. -/
def dense (d : Nat) : KPoly :=
  (List.range (d + 1)).flatMap fun b =>
    let c : Int := (b % 3 : Nat) - 1
    ([0, b], (b + 1 : Int)) :: (if c = 0 then [] else [([1, b], c)])

/-- The corpus cases whose committed fixture verdict is `unsat`. -/
def expectedUnsat : IO (List String) := do
  let text ← IO.FS.readFile "conformance-fixtures/HexCoverings/search.jsonl"
  let mut names := []
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let json ← IO.ofExcept (Json.parse line)
    if (json.getObjValAs? String "verdict").toOption == some "unsat" then
      names := (← IO.ofExcept (json.getObjValAs? String "case")) :: names
  if names.isEmpty then throw <| IO.userError "no unsat fixture records"
  unless names.eraseDups.length == names.length do
    throw <| IO.userError "duplicate unsat fixture case names"
  return names.reverse

/-- Kernel nanoseconds to check `arm k fam == expected`. -/
def kernelTime (env : Environment) (arm : Name) (k : Nat) (fam expected : List KPoly)
    (index : Nat) : IO Nat := do
  let ctx : Core.Context := { fileName := "<bench>", fileMap := default, maxHeartbeats := 0 }
  let (ty, _) ← (MetaM.run' (do
      let lhs := mkApp2 (mkConst arm) (toExpr k) (toExpr fam)
      let eq ← mkAppM ``BEq.beq #[lhs, toExpr expected]
      mkEq eq (mkConst ``Bool.true))).toIO ctx { env }
  let decl := Declaration.thmDecl {
    name := Name.mkSimple s!"__detBench{index}", levelParams := [], type := ty
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"kernel rejected {arm} at level {k}: {← (e.toMessageData {}).toString}"
  let t1 ← IO.monoNanosNow
  return t1 - t0

unsafe def run (args : List String) : IO UInt32 := do
  let trials := (args.findSome? String.toNat?).getD 4
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `HexCoverings.DetBench }] {} (loadExts := true)
  let mut jobs : Array (String × Nat × List KPoly × List KPoly) := #[]
  let degree := args.findSome? fun a => (a.dropPrefix? "dense=").bind (·.toString.toNat?)
  let scale := degree.isSome
  if let some d := degree then
    let fam := [dense d]
    let expected := Cert.projection 1 fam
    unless bareiss 1 fam == expected do
      IO.eprintln s!"dense {d}: compiled Bareiss and Brown projections differ"
      return 1
    jobs := jobs.push (s!"dense{d}", 1, fam, expected)
  let unsat ← if scale then pure [] else expectedUnsat
  for name in unsat do
    -- The Collins fallback and biconditional cases are fixtures only, not part of the
    -- benchmark population.
    if (Corpus.fallback ++ Corpus.biconditionals).any (·.name == name) then continue
    let some case := Corpus.all.find? (·.name == name)
      | IO.eprintln s!"{name}: unsat fixture case missing from the corpus"; return 1
    let φ := case.formula
    let .unsat c := search φ
      | IO.eprintln s!"{case.name}: the search no longer refutes the formula"; return 1
    let some cert := Cert.refutation φ c
      | IO.eprintln s!"{case.name}: refutation export failed"; return 1
    for (k, fam) in (families 0 cert).eraseDups do
      let expected := Cert.projection k fam
      unless bareiss k fam == expected do
        IO.eprintln s!"{case.name}: compiled Bareiss and Brown projections differ"
        return 1
      jobs := jobs.push (case.name, k, fam, expected)
  IO.println "trial,order,case,level,size,family,arm,ns"
  let mut index := 0
  for t in [0:trials] do
    let order := if t % 2 = 0 then #[(`A, ``laplace), (`B, ``bareiss)]
      else #[(`B, ``bareiss), (`A, ``laplace)]
    let orderName := if t % 2 = 0 then "AB" else "BA"
    for (job, j) in jobs.zipIdx do
      let (name, k, fam, expected) := job
      for (tag, arm) in order do
        index := index + 1
        let ns ← kernelTime env arm k fam expected index
        IO.println s!"{t},{orderName},{name},{k},{maxSize fam},{j},{tag},{ns}"
        (← IO.getStdout).flush
  return 0

end Hex.Coverings.DetBench

unsafe def main (args : List String) : IO UInt32 := Hex.Coverings.DetBench.run args
