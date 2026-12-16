import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,17/1024,259/320,1561/1920,65/128,135/256⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,65/128,265/512⟩ := coverOfChecked ⟨decode "BDbXcBbbDdXbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/64,33/2048,1561/1920,49/60,265/512,135/256⟩ := coverOfChecked ⟨decode "DbXBbcBbDbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨33/2048,17/1024,1561/1920,49/60,265/512,135/256⟩ := coverOfChecked ⟨decode "DdXcc", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,265/512,135/256⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,65/128,135/256⟩ := joinCovers .x node1 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨1/64,17/1024,259/320,49/60,65/128,135/256⟩ := joinCovers .delta node0 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨17/1024,9/512,259/320,1561/1920,65/128,135/256⟩ := coverOfChecked ⟨decode "XBcDbbBcDcc", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨17/1024,9/512,1561/1920,49/60,65/128,265/512⟩ := coverOfChecked ⟨decode "BDcbDbb", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨17/1024,9/512,1561/1920,49/60,265/512,135/256⟩ := coverOfChecked ⟨decode "BDXbbcDbb", by decide +kernel⟩
private theorem node10 : LocalCover 1 ⟨17/1024,9/512,1561/1920,49/60,65/128,135/256⟩ := joinCovers .x node8 node9 (by decide +kernel) (by decide +kernel)
private theorem node11 : LocalCover 1 ⟨17/1024,9/512,259/320,49/60,65/128,135/256⟩ := joinCovers .delta node7 node10 (by decide +kernel) (by decide +kernel)
theorem frontier11 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,65/128,135/256⟩ := joinCovers .beta node6 node11 (by decide +kernel) (by decide +kernel)
end PPT.Five
