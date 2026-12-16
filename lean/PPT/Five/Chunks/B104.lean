import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,13/1024,161/192,539/640,125/256,255/512⟩ := coverOfChecked ⟨decode "BDXaaaDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/256,13/1024,161/192,539/640,255/512,65/128⟩ := coverOfChecked ⟨decode "BDTaDaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,13/1024,161/192,539/640,125/256,65/128⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨3/256,13/1024,539/640,203/240,125/256,65/128⟩ := coverOfChecked ⟨decode "XBaaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨3/256,13/1024,161/192,203/240,125/256,65/128⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨13/1024,7/512,161/192,203/240,125/256,65/128⟩ := coverOfChecked ⟨decode "DXBDaaaBaaa", by decide +kernel⟩
theorem frontier137 : LocalCover 1 ⟨3/256,7/512,161/192,203/240,125/256,65/128⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
