import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier56 : LocalCover 1 ⟨1/128,5/512,203/240,413/480,55/128,15/32⟩ := coverOfChecked ⟨decode "DTXBTTT", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨5/512,11/1024,203/240,273/320,55/128,115/256⟩ := coverOfChecked ⟨decode "DTXBTaBTDTT", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨11/1024,3/256,203/240,273/320,55/128,115/256⟩ := coverOfChecked ⟨decode "DXBaaBDTaaXaa", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨5/512,3/256,203/240,273/320,55/128,115/256⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨5/512,11/1024,203/240,273/320,115/256,15/32⟩ := coverOfChecked ⟨decode "DTXBTTT", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨11/1024,3/256,203/240,1631/1920,115/256,15/32⟩ := coverOfChecked ⟨decode "XBDTaDaaBDTTDaa", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨11/1024,3/256,1631/1920,273/320,115/256,15/32⟩ := coverOfChecked ⟨decode "XBaaa", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨11/1024,3/256,203/240,273/320,115/256,15/32⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨5/512,3/256,203/240,273/320,115/256,15/32⟩ := joinCovers .beta node4 node7 (by decide +kernel) (by decide +kernel)
theorem frontier57 : LocalCover 1 ⟨5/512,3/256,203/240,273/320,55/128,15/32⟩ := joinCovers .x node3 node8 (by decide +kernel) (by decide +kernel)
end PPT.Five
