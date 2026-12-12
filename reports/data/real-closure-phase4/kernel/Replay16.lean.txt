import KernelReplay.RationalRoot
open Hex Hex.SignDet Hex.RealClosure.Algebraic.KernelReplay.RationalRoot

set_option profiler true
set_option profiler.threshold 0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def root : Descriptor Rat Nat Sturm.orderSign 7 :=
  rational_root% (⟨7, DensePoly.ofCoeffs #[20922789888000, -70734282393600, 102992244837120, -87077748875904, 48366009233424, -18861567058880, 5374523477960, -1146901283528, 185953177553, -23057159840, 2185031420, -156952432, 8394022, -323680, 8500, -136, 1], .finite (1/2),
    .finite (3/2), [], []⟩ : RawDescriptor Rat Nat)
