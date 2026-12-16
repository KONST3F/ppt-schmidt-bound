import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,7/512,203/240,273/320,25/64,55/128⟩ := coverOfChecked ⟨decode "XaBDaaDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/256,7/512,273/320,413/480,25/64,55/128⟩ := coverOfChecked ⟨decode "XBaaBDaaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,7/512,203/240,413/480,25/64,55/128⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨7/512,1/64,203/240,413/480,25/64,55/128⟩ := coverOfChecked ⟨decode "DXaBaaXaa", by decide +kernel⟩
theorem frontier60 : LocalCover 1 ⟨3/256,1/64,203/240,413/480,25/64,55/128⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
