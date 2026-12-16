import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,9/512,77/96,259/320,15/32,65/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,15/32,125/256⟩ := coverOfChecked ⟨decode "BDbXacDbc", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/64,17/1024,259/320,1561/1920,125/256,65/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,125/256,255/512⟩ := coverOfChecked ⟨decode "BDbbDbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,255/512,65/128⟩ := coverOfChecked ⟨decode "BDbXbbDcb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,125/256,65/128⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨1/64,17/1024,259/320,49/60,125/256,65/128⟩ := joinCovers .delta node2 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨17/1024,9/512,259/320,49/60,125/256,65/128⟩ := coverOfChecked ⟨decode "DXcBccXcBDbbc", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,125/256,65/128⟩ := joinCovers .beta node6 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,15/32,65/128⟩ := joinCovers .x node1 node8 (by decide +kernel) (by decide +kernel)
theorem frontier8 : LocalCover 1 ⟨1/64,9/512,77/96,49/60,15/32,65/128⟩ := joinCovers .delta node0 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
