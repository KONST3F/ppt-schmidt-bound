import PPT.EndToEnd.ThreeContract
import PPT.Four.FrameGate

namespace PPT.EndToEnd
open scoped BigOperators ComplexOrder

/-- The remaining d=4 obligation is exactly the complex common-kernel
incidence statement in adapted bases (no unverified d=3/Schur theorem). -/
theorem four_region_from_geometry (geometry : PPT.Four.CommonKernelFrameGate) : Goal ℂ 4 :=
  PPT.Four.four_region_from_common_kernel concrete_two_by_three geometry

end PPT.EndToEnd
