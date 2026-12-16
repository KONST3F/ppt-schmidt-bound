import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,13/1024,161/192,539/640,15/32,245/512⟩ := coverOfChecked ⟨decode "BDXaaXaaDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/256,13/1024,161/192,539/640,245/512,125/256⟩ := coverOfChecked ⟨decode "BDXaaXaaDaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,13/1024,161/192,539/640,15/32,125/256⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨3/256,13/1024,539/640,203/240,15/32,125/256⟩ := coverOfChecked ⟨decode "XBDaaaBDaaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨3/256,13/1024,161/192,203/240,15/32,125/256⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨13/1024,7/512,161/192,203/240,15/32,125/256⟩ := coverOfChecked ⟨decode "DXBDaaaBDaaaXaa", by decide +kernel⟩
theorem frontier136 : LocalCover 1 ⟨3/256,7/512,161/192,203/240,15/32,125/256⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
