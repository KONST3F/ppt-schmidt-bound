import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨29/2048,15/1024,105/128,3157/3840,135/256,275/512⟩ := coverOfChecked ⟨decode "XBcDcXbbBcDcc", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨29/2048,15/1024,3157/3840,791/960,135/256,545/1024⟩ := coverOfChecked ⟨decode "BDXbbbDbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨29/2048,15/1024,3157/3840,791/960,545/1024,275/512⟩ := coverOfChecked ⟨decode "BDXbbbDbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨29/2048,15/1024,3157/3840,791/960,135/256,275/512⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier116 : LocalCover 1 ⟨29/2048,15/1024,105/128,791/960,135/256,275/512⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
