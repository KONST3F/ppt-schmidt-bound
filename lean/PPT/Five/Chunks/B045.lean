import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier63 : LocalCover 1 ⟨0,1/128,49/60,7/8,15/32,5/8⟩ := coverOfChecked ⟨decode "DTXBTDTTBTT", by decide +kernel⟩
theorem frontier64 : LocalCover 1 ⟨1/128,3/256,49/60,133/160,15/32,35/64⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
end PPT.Five
