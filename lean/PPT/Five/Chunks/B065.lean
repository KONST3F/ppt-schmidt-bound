import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier89 : LocalCover 1 ⟨3/256,13/1024,791/960,133/160,65/128,135/256⟩ := coverOfChecked ⟨decode "DTT", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,27/2048,791/960,1057/1280,65/128,265/512⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,27/2048,1057/1280,1589/1920,65/128,265/512⟩ := coverOfChecked ⟨decode "XBTDTXBTTTBTDTT", by decide +kernel⟩
theorem frontier90 : LocalCover 1 ⟨13/1024,27/2048,791/960,1589/1920,65/128,265/512⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
end PPT.Five
