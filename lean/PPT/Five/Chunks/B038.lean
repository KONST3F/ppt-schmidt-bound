import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/128,3/256,203/240,413/480,5/16,25/64⟩ := coverOfChecked ⟨decode "XEBTDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/128,3/256,413/480,7/8,5/16,45/128⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/128,5/512,413/480,7/8,45/128,25/64⟩ := coverOfChecked ⟨decode "DXaBTDaaXaBDaaa", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨5/512,3/256,413/480,7/8,45/128,25/64⟩ := coverOfChecked ⟨decode "DXaaXaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/128,3/256,413/480,7/8,45/128,25/64⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨1/128,3/256,413/480,7/8,5/16,25/64⟩ := joinCovers .x node1 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨1/128,3/256,203/240,7/8,5/16,25/64⟩ := joinCovers .delta node0 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨3/256,1/64,203/240,413/480,5/16,25/64⟩ := coverOfChecked ⟨decode "XEBDaaa", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨3/256,1/64,413/480,7/8,5/16,25/64⟩ := coverOfChecked ⟨decode "XEBDaaDaE", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨3/256,1/64,203/240,7/8,5/16,25/64⟩ := joinCovers .delta node7 node8 (by decide +kernel) (by decide +kernel)
theorem frontier54 : LocalCover 1 ⟨1/128,1/64,203/240,7/8,5/16,25/64⟩ := joinCovers .beta node6 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
