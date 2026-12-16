import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨27/2048,55/4096,791/960,1057/1280,255/512,515/1024⟩ := coverOfChecked ⟨decode "DbXBbbBbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨55/4096,7/512,791/960,1057/1280,255/512,515/1024⟩ := coverOfChecked ⟨decode "DXbbXbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,255/512,515/1024⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨27/2048,55/4096,791/960,1057/1280,515/1024,65/128⟩ := coverOfChecked ⟨decode "DbXBbbBbDbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨55/4096,7/512,791/960,1057/1280,515/1024,65/128⟩ := coverOfChecked ⟨decode "DXBbbBbbXbb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,515/1024,65/128⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier73 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,255/512,65/128⟩ := joinCovers .x node2 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
