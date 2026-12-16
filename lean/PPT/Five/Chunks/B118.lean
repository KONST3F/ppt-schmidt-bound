import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/128,5/512,203/240,413/480,15/32,65/128⟩ := coverOfChecked ⟨decode "DTT", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨5/512,11/1024,203/240,273/320,15/32,125/256⟩ := coverOfChecked ⟨decode "DTT", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨11/1024,3/256,203/240,273/320,15/32,125/256⟩ := coverOfChecked ⟨decode "DXBDTTaBTaXaa", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨5/512,3/256,203/240,273/320,15/32,125/256⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨5/512,3/256,203/240,273/320,125/256,65/128⟩ := coverOfChecked ⟨decode "BTDXBTaaa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨5/512,3/256,203/240,273/320,15/32,65/128⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨5/512,3/256,273/320,413/480,15/32,65/128⟩ := coverOfChecked ⟨decode "XBDaaaBaa", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨5/512,3/256,203/240,413/480,15/32,65/128⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨1/128,3/256,203/240,413/480,15/32,65/128⟩ := joinCovers .beta node0 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨1/128,3/256,203/240,413/480,65/128,35/64⟩ := coverOfChecked ⟨decode "BTDXBTDaaBTaa", by decide +kernel⟩
theorem frontier154 : LocalCover 1 ⟨1/128,3/256,203/240,413/480,15/32,35/64⟩ := joinCovers .x node8 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
