import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier155 : LocalCover 1 ⟨1/128,3/256,413/480,7/8,15/32,35/64⟩ := coverOfChecked ⟨decode "XBDXBTaaEEE", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/256,7/512,203/240,273/320,15/32,65/128⟩ := coverOfChecked ⟨decode "XBDXaaaDaaBDaaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,7/512,273/320,413/480,15/32,65/128⟩ := coverOfChecked ⟨decode "a", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨3/256,7/512,203/240,413/480,15/32,65/128⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨7/512,1/64,203/240,413/480,15/32,65/128⟩ := coverOfChecked ⟨decode "DXaaE", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨3/256,1/64,203/240,413/480,15/32,65/128⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨3/256,1/64,203/240,413/480,65/128,35/64⟩ := coverOfChecked ⟨decode "BDaEE", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨3/256,1/64,203/240,413/480,15/32,35/64⟩ := joinCovers .x node5 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨3/256,1/64,413/480,7/8,15/32,35/64⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier156 : LocalCover 1 ⟨3/256,1/64,203/240,7/8,15/32,35/64⟩ := joinCovers .delta node7 node8 (by decide +kernel) (by decide +kernel)
theorem frontier157 : LocalCover 1 ⟨1/128,1/64,203/240,7/8,35/64,5/8⟩ := coverOfChecked ⟨decode "BDXBTaEEE", by decide +kernel⟩
end PPT.Five
