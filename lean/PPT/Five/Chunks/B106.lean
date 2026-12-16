import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,1/64,161/192,203/240,15/32,125/256⟩ := coverOfChecked ⟨decode "BDXaaaDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,1/64,161/192,203/240,125/256,65/128⟩ := coverOfChecked ⟨decode "BDXaaaDaa", by decide +kernel⟩
theorem frontier139 : LocalCover 1 ⟨7/512,1/64,161/192,203/240,15/32,65/128⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨3/256,13/1024,133/160,1603/1920,65/128,135/256⟩ := coverOfChecked ⟨decode "XBTDTXBTTTBTDTT", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨3/256,13/1024,1603/1920,161/192,65/128,135/256⟩ := coverOfChecked ⟨decode "XBTDXbaaBTDba", by decide +kernel⟩
theorem frontier140 : LocalCover 1 ⟨3/256,13/1024,133/160,161/192,65/128,135/256⟩ := joinCovers .delta node3 node4 (by decide +kernel) (by decide +kernel)
end PPT.Five
