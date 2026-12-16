import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/128,5/512,413/480,833/960,25/64,55/128⟩ := coverOfChecked ⟨decode "XBTDaaBTDXaaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/128,5/512,833/960,7/8,25/64,55/128⟩ := coverOfChecked ⟨decode "XBDTaaBDTaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/128,5/512,413/480,7/8,25/64,55/128⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨5/512,3/256,413/480,7/8,25/64,55/128⟩ := coverOfChecked ⟨decode "DXBDaaaBDaaaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/128,3/256,413/480,7/8,25/64,55/128⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨1/128,5/512,413/480,7/8,55/128,15/32⟩ := coverOfChecked ⟨decode "DXBTDaaBTDTaa", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨5/512,3/256,413/480,7/8,55/128,15/32⟩ := coverOfChecked ⟨decode "DXBDaaaaE", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨1/128,3/256,413/480,7/8,55/128,15/32⟩ := joinCovers .beta node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier59 : LocalCover 1 ⟨1/128,3/256,413/480,7/8,25/64,15/32⟩ := joinCovers .x node4 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
