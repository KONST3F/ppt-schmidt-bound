import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,65/128,265/512⟩ := coverOfChecked ⟨decode "BDXbcXbbDXbbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,33/2048,49/60,105/128,265/512,135/256⟩ := coverOfChecked ⟨decode "DXBcbBcbXbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨33/2048,17/1024,49/60,105/128,265/512,135/256⟩ := coverOfChecked ⟨decode "DXbbc", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,265/512,135/256⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,65/128,135/256⟩ := joinCovers .x node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨1/64,17/1024,105/128,791/960,65/128,265/512⟩ := coverOfChecked ⟨decode "BDXbbbDba", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨1/64,17/1024,105/128,791/960,265/512,135/256⟩ := coverOfChecked ⟨decode "BDXbbbDba", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨1/64,17/1024,105/128,791/960,65/128,135/256⟩ := joinCovers .x node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier171 : LocalCover 1 ⟨1/64,17/1024,49/60,791/960,65/128,135/256⟩ := joinCovers .delta node4 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
