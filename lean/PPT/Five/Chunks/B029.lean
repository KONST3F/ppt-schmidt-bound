import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier42 : LocalCover 1 ⟨1/128,3/256,49/60,133/160,25/64,15/32⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
theorem frontier43 : LocalCover 1 ⟨1/128,3/256,133/160,203/240,25/64,55/128⟩ := coverOfChecked ⟨decode "BTDTXaBTDaXaa", by decide +kernel⟩
end PPT.Five
