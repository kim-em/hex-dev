import HexCoverings
open Hex Hex.Coverings Hex.RealFormula

/-- A left-deep conjunction of `n + 1` atoms. -/
def chain : Nat → Kernel.Body
  | 0 => .atom [([1], 1)] .lt
  | n + 1 => .and (chain n) (.atom [([n + 2], 1)] .lt)

theorem t : (Kernel.atomPolys (chain 2047)).length == 2048 := by decide +kernel
