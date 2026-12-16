import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/128,5/512,133/160,203/240,55/128,15/32⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨5/512,3/256,133/160,161/192,55/128,15/32⟩ := coverOfChecked ⟨decode "XBTDTTBTT", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨5/512,11/1024,161/192,203/240,55/128,115/256⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨11/1024,3/256,161/192,539/640,55/128,115/256⟩ := coverOfChecked ⟨decode "XBTaBTDTa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨11/1024,3/256,539/640,203/240,55/128,115/256⟩ := coverOfChecked ⟨decode "XBTaBTDaa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨11/1024,3/256,161/192,203/240,55/128,115/256⟩ := joinCovers .delta node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨5/512,3/256,161/192,203/240,55/128,115/256⟩ := joinCovers .beta node2 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨5/512,11/1024,161/192,203/240,115/256,15/32⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨11/1024,3/256,161/192,539/640,115/256,15/32⟩ := coverOfChecked ⟨decode "XBTDTTBTDTT", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨11/1024,3/256,539/640,203/240,115/256,15/32⟩ := coverOfChecked ⟨decode "XBTDaaBTDXaaa", by decide +kernel⟩
private theorem node10 : LocalCover 1 ⟨11/1024,3/256,161/192,203/240,115/256,15/32⟩ := joinCovers .delta node8 node9 (by decide +kernel) (by decide +kernel)
private theorem node11 : LocalCover 1 ⟨5/512,3/256,161/192,203/240,115/256,15/32⟩ := joinCovers .beta node7 node10 (by decide +kernel) (by decide +kernel)
private theorem node12 : LocalCover 1 ⟨5/512,3/256,161/192,203/240,55/128,15/32⟩ := joinCovers .x node6 node11 (by decide +kernel) (by decide +kernel)
private theorem node13 : LocalCover 1 ⟨5/512,3/256,133/160,203/240,55/128,15/32⟩ := joinCovers .delta node1 node12 (by decide +kernel) (by decide +kernel)
theorem frontier44 : LocalCover 1 ⟨1/128,3/256,133/160,203/240,55/128,15/32⟩ := joinCovers .beta node0 node13 (by decide +kernel) (by decide +kernel)
end PPT.Five
