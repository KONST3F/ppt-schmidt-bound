import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨5/512,11/1024,273/320,413/480,55/128,115/256⟩ := coverOfChecked ⟨decode "DXBTaBTaXaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨11/1024,3/256,273/320,413/480,55/128,115/256⟩ := coverOfChecked ⟨decode "DXaaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨5/512,3/256,273/320,413/480,55/128,115/256⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨5/512,3/256,273/320,413/480,115/256,15/32⟩ := coverOfChecked ⟨decode "BDXBTaaaDaa", by decide +kernel⟩
theorem frontier58 : LocalCover 1 ⟨5/512,3/256,273/320,413/480,55/128,15/32⟩ := joinCovers .x node2 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
