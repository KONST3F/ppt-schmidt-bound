import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,25/2048,133/160,1603/1920,125/256,255/512⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨25/2048,13/1024,133/160,3199/3840,125/256,255/512⟩ := coverOfChecked ⟨decode "XBTTT", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨25/2048,13/1024,3199/3840,1603/1920,125/256,255/512⟩ := coverOfChecked ⟨decode "XBTDTaBTDTa", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨25/2048,13/1024,133/160,1603/1920,125/256,255/512⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨3/256,13/1024,133/160,1603/1920,125/256,255/512⟩ := joinCovers .beta node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨3/256,13/1024,133/160,1603/1920,255/512,65/128⟩ := coverOfChecked ⟨decode "BTDTXBTDTTBTDTT", by decide +kernel⟩
theorem frontier132 : LocalCover 1 ⟨3/256,13/1024,133/160,1603/1920,125/256,65/128⟩ := joinCovers .x node4 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
