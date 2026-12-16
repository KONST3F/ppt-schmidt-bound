import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier208 : LocalCover 1 ⟨0,1/4,0,14/15,5/2,5⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier209 : LocalCover 3 ⟨0,1/4,0,14/15,0,5⟩ := coverOfChecked ⟨decode "XBDEEEBEE", by decide +kernel⟩
theorem frontier210 : LocalCover 5 ⟨0,1/4,0,14/15,0,5⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
end PPT.Five
