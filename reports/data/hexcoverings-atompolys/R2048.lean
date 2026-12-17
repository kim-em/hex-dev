import HexCoverings
open Hex Hex.Coverings Hex.RealFormula

/-- A right-deep conjunction of `n + 1` atoms. -/
def chain : Nat → Kernel.Body
  | 0 => .atom [([1], 1)] .lt
  | n + 1 => .and (.atom [([n + 2], 1)] .lt) (chain n)

theorem t : (Kernel.atomPolys (chain 2047)).length == 2048 := by decide +kernel
