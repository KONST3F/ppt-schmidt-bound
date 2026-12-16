import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,29/2048,105/128,791/960,125/256,255/512⟩ := coverOfChecked ⟨decode "DbXBDbbbBDbbDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨29/2048,15/1024,105/128,791/960,125/256,255/512⟩ := coverOfChecked ⟨decode "DXbBcbXbBbb", by decide +kernel⟩
theorem frontier80 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,125/256,255/512⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
end PPT.Five
