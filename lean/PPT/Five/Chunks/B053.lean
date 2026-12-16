import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,255/512,515/1024⟩ := coverOfChecked ⟨decode "BDXbbXbbDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨27/2048,55/4096,1057/1280,1589/1920,515/1024,65/128⟩ := coverOfChecked ⟨decode "DXBbbBbbXbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨55/4096,7/512,1057/1280,1589/1920,515/1024,65/128⟩ := coverOfChecked ⟨decode "DXbbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,515/1024,65/128⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier74 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,255/512,65/128⟩ := joinCovers .x node0 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
