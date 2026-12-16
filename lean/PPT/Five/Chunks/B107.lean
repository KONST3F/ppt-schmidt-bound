import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,27/2048,133/160,1603/1920,65/128,265/512⟩ := coverOfChecked ⟨decode "DXBDTabBDTTaXba", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨27/2048,7/512,133/160,1603/1920,65/128,265/512⟩ := coverOfChecked ⟨decode "DXaaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,65/128,265/512⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,265/512,135/256⟩ := coverOfChecked ⟨decode "BDXBbabbDba", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,65/128,135/256⟩ := joinCovers .x node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨13/1024,7/512,1603/1920,161/192,65/128,135/256⟩ := coverOfChecked ⟨decode "XBDaabBDaaa", by decide +kernel⟩
theorem frontier141 : LocalCover 1 ⟨13/1024,7/512,133/160,161/192,65/128,135/256⟩ := joinCovers .delta node4 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
