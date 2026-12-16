import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,15/1024,49/60,105/128,15/32,125/256⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,15/32,245/512⟩ := coverOfChecked ⟨decode "BDbbDaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,245/512,125/256⟩ := coverOfChecked ⟨decode "BDbXbcDcc", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,15/32,125/256⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨7/512,15/1024,49/60,791/960,15/32,125/256⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,15/32,125/256⟩ := coverOfChecked ⟨decode "XbBDbbDbb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,15/32,125/256⟩ := coverOfChecked ⟨decode "XBbbBDbbDba", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨15/1024,1/64,49/60,791/960,15/32,125/256⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier78 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,15/32,125/256⟩ := joinCovers .beta node4 node7 (by decide +kernel) (by decide +kernel)
theorem frontier79 : LocalCover 1 ⟨7/512,15/1024,49/60,105/128,125/256,65/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
end PPT.Five
