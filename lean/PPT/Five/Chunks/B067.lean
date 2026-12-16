import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨27/2048,55/4096,1057/1280,1589/1920,65/128,525/1024⟩ := coverOfChecked ⟨decode "DXBDbbbBDbbbXbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨55/4096,7/512,1057/1280,1589/1920,65/128,525/1024⟩ := coverOfChecked ⟨decode "DXbbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,65/128,525/1024⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨27/2048,55/4096,1057/1280,1589/1920,525/1024,265/512⟩ := coverOfChecked ⟨decode "DXBDTbbBDTTbXbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨55/4096,7/512,1057/1280,1589/1920,525/1024,265/512⟩ := coverOfChecked ⟨decode "DXbbb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,525/1024,265/512⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier92 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,65/128,265/512⟩ := joinCovers .x node2 node5 (by decide +kernel) (by decide +kernel)
theorem frontier93 : LocalCover 1 ⟨13/1024,27/2048,791/960,1589/1920,265/512,135/256⟩ := coverOfChecked ⟨decode "DTXBTTT", by decide +kernel⟩
end PPT.Five
