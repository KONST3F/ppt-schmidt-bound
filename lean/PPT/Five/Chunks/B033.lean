import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier49 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,55/128,115/256⟩ := coverOfChecked ⟨decode "BDXabXaBbaDbXaa", by decide +kernel⟩
end PPT.Five
