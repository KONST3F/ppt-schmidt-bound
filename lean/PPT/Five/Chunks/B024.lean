import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/128,7/256,63/80,77/96,15/32,65/128⟩ := coverOfChecked ⟨decode "BDbcDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/128,13/512,63/80,77/96,65/128,35/64⟩ := coverOfChecked ⟨decode "DXcBecXcBdb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/512,7/256,63/80,77/96,65/128,35/64⟩ := coverOfChecked ⟨decode "DXbcXbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨3/128,7/256,63/80,77/96,65/128,35/64⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨3/128,7/256,63/80,77/96,15/32,35/64⟩ := joinCovers .x node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨3/128,7/256,77/96,49/60,15/32,65/128⟩ := coverOfChecked ⟨decode "BDdcDba", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨3/128,7/256,77/96,49/60,65/128,35/64⟩ := coverOfChecked ⟨decode "BDXbcXaaDca", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨3/128,7/256,77/96,49/60,15/32,35/64⟩ := joinCovers .x node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier34 : LocalCover 1 ⟨3/128,7/256,63/80,49/60,15/32,35/64⟩ := joinCovers .delta node4 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
