import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,27/2048,791/960,1057/1280,255/512,65/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,27/2048,1057/1280,1589/1920,255/512,515/1024⟩ := coverOfChecked ⟨decode "BTDXBTbBTTXbBTb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,27/2048,1057/1280,1589/1920,515/1024,65/128⟩ := coverOfChecked ⟨decode "BTDTXBTbBTb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨13/1024,27/2048,1057/1280,1589/1920,255/512,65/128⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier72 : LocalCover 1 ⟨13/1024,27/2048,791/960,1589/1920,255/512,65/128⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
