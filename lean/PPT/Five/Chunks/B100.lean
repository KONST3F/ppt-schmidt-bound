import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,25/2048,1603/1920,161/192,125/256,255/512⟩ := coverOfChecked ⟨decode "DTT", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨25/2048,13/1024,1603/1920,161/192,125/256,255/512⟩ := coverOfChecked ⟨decode "DXBDTTaBTaXaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,13/1024,1603/1920,161/192,125/256,255/512⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨3/256,13/1024,1603/1920,161/192,255/512,65/128⟩ := coverOfChecked ⟨decode "BTDXBTaBTaXaa", by decide +kernel⟩
theorem frontier133 : LocalCover 1 ⟨3/256,13/1024,1603/1920,161/192,125/256,65/128⟩ := joinCovers .x node2 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
