import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,25/2048,1603/1920,161/192,15/32,245/512⟩ := coverOfChecked ⟨decode "DTXBTaBTT", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨25/2048,13/1024,1603/1920,161/192,15/32,245/512⟩ := coverOfChecked ⟨decode "DXabXaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,13/1024,1603/1920,161/192,15/32,245/512⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨3/256,25/2048,1603/1920,161/192,245/512,125/256⟩ := coverOfChecked ⟨decode "DTXBTTT", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨25/2048,13/1024,1603/1920,161/192,245/512,125/256⟩ := coverOfChecked ⟨decode "DXBbaBbaXaa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨3/256,13/1024,1603/1920,161/192,245/512,125/256⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier130 : LocalCover 1 ⟨3/256,13/1024,1603/1920,161/192,15/32,125/256⟩ := joinCovers .x node2 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
