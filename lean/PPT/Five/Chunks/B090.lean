import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨15/1024,31/2048,105/128,3157/3840,135/256,275/512⟩ := coverOfChecked ⟨decode "XBDcbDbbBDbbDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨15/1024,31/2048,3157/3840,791/960,135/256,275/512⟩ := coverOfChecked ⟨decode "XBbbBbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨15/1024,31/2048,105/128,791/960,135/256,275/512⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨31/2048,1/64,105/128,791/960,135/256,275/512⟩ := coverOfChecked ⟨decode "DXcbXbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,135/256,275/512⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨15/1024,31/2048,105/128,791/960,275/512,35/64⟩ := coverOfChecked ⟨decode "DXBDbbcBDbbbXbb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨31/2048,1/64,105/128,791/960,275/512,35/64⟩ := coverOfChecked ⟨decode "DXbbb", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,275/512,35/64⟩ := joinCovers .beta node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier120 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,135/256,35/64⟩ := joinCovers .x node4 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
