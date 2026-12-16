import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,33/2048,49/60,105/128,135/256,275/512⟩ := coverOfChecked ⟨decode "DXBDbbbBDbbbXbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨33/2048,17/1024,49/60,105/128,135/256,275/512⟩ := coverOfChecked ⟨decode "DXbbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,135/256,275/512⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨1/64,33/2048,49/60,105/128,275/512,35/64⟩ := coverOfChecked ⟨decode "DXBcbBcbXbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨33/2048,17/1024,49/60,105/128,275/512,35/64⟩ := coverOfChecked ⟨decode "DXbbb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,275/512,35/64⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,135/256,35/64⟩ := joinCovers .x node2 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨1/64,17/1024,105/128,791/960,135/256,35/64⟩ := coverOfChecked ⟨decode "XBDcbDbaBDbab", by decide +kernel⟩
theorem frontier173 : LocalCover 1 ⟨1/64,17/1024,49/60,791/960,135/256,35/64⟩ := joinCovers .delta node6 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
