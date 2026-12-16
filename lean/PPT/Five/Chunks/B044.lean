import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,7/512,203/240,273/320,55/128,115/256⟩ := coverOfChecked ⟨decode "BDXaaaDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/256,7/512,203/240,273/320,115/256,15/32⟩ := coverOfChecked ⟨decode "BDXaaaDaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,7/512,203/240,273/320,55/128,15/32⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨3/256,7/512,273/320,413/480,55/128,15/32⟩ := coverOfChecked ⟨decode "XBDaaaBaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨3/256,7/512,203/240,413/480,55/128,15/32⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨7/512,1/64,203/240,413/480,55/128,15/32⟩ := coverOfChecked ⟨decode "DXBDaaaBDaaaa", by decide +kernel⟩
theorem frontier61 : LocalCover 1 ⟨3/256,1/64,203/240,413/480,55/128,15/32⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
theorem frontier62 : LocalCover 1 ⟨3/256,1/64,413/480,7/8,25/64,15/32⟩ := coverOfChecked ⟨decode "XBDXaaEaBaE", by decide +kernel⟩
end PPT.Five
