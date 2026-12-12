import KernelReplay.RationalRoot
open Hex Hex.SignDet Hex.RealClosure.Algebraic.KernelReplay.RationalRoot

set_option profiler true
set_option profiler.threshold 0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def root : Descriptor Rat Nat Sturm.orderSign 7 :=
  rational_root% (⟨7, DensePoly.ofCoeffs #[24, -50, 35, -10, 1], .finite (1/2),
    .finite (3/2), [], []⟩ : RawDescriptor Rat Nat)
