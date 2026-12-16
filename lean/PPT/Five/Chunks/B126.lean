import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,125/256,255/512⟩ := coverOfChecked ⟨decode "BDbbDba", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,255/512,65/128⟩ := coverOfChecked ⟨decode "BDXbbcDbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,125/256,65/128⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨1/64,17/1024,105/128,791/960,125/256,65/128⟩ := coverOfChecked ⟨decode "XBDbabBDbbDba", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/64,17/1024,49/60,791/960,125/256,65/128⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨17/1024,9/512,49/60,791/960,125/256,65/128⟩ := coverOfChecked ⟨decode "DXcBDbabXbBba", by decide +kernel⟩
theorem frontier168 : LocalCover 1 ⟨1/64,9/512,49/60,791/960,125/256,65/128⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
