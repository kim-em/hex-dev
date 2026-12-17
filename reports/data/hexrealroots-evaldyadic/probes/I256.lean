import HexRealRoots.Basic
open Hex
def p : ZPoly := DensePoly.ofCoeffs ((List.range 257).map fun i => ((i % 7 : Nat) : Int) - 3).toArray
theorem t : (ZPoly.evalDyadic p 1 == Dyadic.ofInt (-5)) = true := by decide +kernel
