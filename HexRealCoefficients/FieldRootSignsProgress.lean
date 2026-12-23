/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.IsolationAssembly
public import HexRealCoefficients.FieldRootSigns
public section
/-! Progress of the root sign table producer: `build_success` shows that
`FieldRootSigns.Table` construction succeeds on every formula once isolation
construction has succeeded, checking each row, domain and root query. -/
namespace Hex.RCF.RealCoefficients.FieldRootSigns.Table
variable {E : Type u} [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E]
  [Neg E] [Inv E] [NatCast E]
variable (f : E → ℝ) (hz : ∀ a, f a = 0 ↔ a = 0)
  (h1 : f 1 = 1) (ha : ∀ a b, f (a+b) = f a + f b)
  (hs : ∀ a b, f (a-b) = f a - f b) (hm : ∀ a b, f (a*b) = f a * f b)
  (hn : ∀ a, f (-a) = -f a) (hi : ∀ a, f a⁻¹ = (f a)⁻¹)
  (hnat : ∀ n : Nat, f (n : E) = (n : ℝ))
  (sign : E → Int) (hsign : ∀ a, sign a = (SignType.sign (f a) : Int))
  (point : Dyadic → E)
include hz h1 ha hs hm hn hi hnat hsign

/-- The actual root-sign table producer succeeds on every formula after
isolation construction succeeds. Missing rows, malformed domains and copied
root queries cannot be assumed away: their checks are proved here. -/
theorem build_success {Ctx : Type v} [DecidableEq Ctx]
    (context : Ctx) (head : DensePoly E) (isolations : IsolationCert)
    (cert : IsolationReplay E Ctx)
    (produced : IsolationReplay.build sign point context head isolations = some cert)
    (query : RealFormula.Poly n → DensePoly E) (formula : RealFormula.QF n) :
    ∃ table, build sign point context head cert query formula = some table := by
  classical
  have checked := (IsolationReplay.build_checked sign point context head isolations cert produced).2
  have chain := IsolationReplay.build_squarefree sign point context head isolations cert produced
  let table := rowsFrom sign point context head cert query formula
    (fun atom => SignedRemainderChain.build sign (Sturm.normalize sign) head (query atom))
  have accepted : table.checkRows formula (fun atom i evidence =>
      let interval := cert.isolations.intervals[i]
      Sturm.check sign context head (query atom)
        (.finite (point interval.lower)) (.finite (point interval.upper))
        evidence.value evidence) = true := by
    simp only [checkRows, table, rowsFrom, List.map_map, Function.comp_def, List.map_id',
      decide_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro row member
    obtain ⟨atom, _, rowEq⟩ := List.mem_map.mp member
    subst row
    apply List.all_eq_true.mpr
    intro i _
    have queryChecked := IsolationReplay.queryAt_checked f hz h1 ha hs hm hn hi hnat
      sign hsign point context head (query atom) cert checked chain i
    simpa only [Vector.getElem_ofFn, Fin.getElem_fin, IsolationReplay.queryAt] using queryChecked
  refine ⟨table, ?_⟩
  rw [build_eq, buildFrom_map]
  exact ite_eq_left_of_eq_true _ _ (eq_true accepted)

end Hex.RCF.RealCoefficients.FieldRootSigns.Table
