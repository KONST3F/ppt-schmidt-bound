import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier66 : LocalCover 1 ⟨3/256,7/512,49/60,791/960,15/32,65/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
theorem frontier67 : LocalCover 1 ⟨3/256,13/1024,791/960,133/160,15/32,125/256⟩ := coverOfChecked ⟨decode "DTXBTDTXbTBTDTT", by decide +kernel⟩
end PPT.Five
