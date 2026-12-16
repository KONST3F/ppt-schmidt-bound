import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨27/2048,55/4096,791/960,1057/1280,65/128,525/1024⟩ := coverOfChecked ⟨decode "DbXBbDbbBbDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨55/4096,7/512,791/960,1057/1280,65/128,525/1024⟩ := coverOfChecked ⟨decode "DXBbbBbcXBbbBbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,65/128,525/1024⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨27/2048,55/4096,791/960,1057/1280,525/1024,265/512⟩ := coverOfChecked ⟨decode "DbXBTDbbBTDbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨55/4096,7/512,791/960,1267/1536,525/1024,265/512⟩ := coverOfChecked ⟨decode "XBbDbbBbDbb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨55/4096,7/512,1267/1536,1057/1280,525/1024,265/512⟩ := coverOfChecked ⟨decode "XBbbBbb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨55/4096,7/512,791/960,1057/1280,525/1024,265/512⟩ := joinCovers .delta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,525/1024,265/512⟩ := joinCovers .beta node3 node6 (by decide +kernel) (by decide +kernel)
theorem frontier91 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,65/128,265/512⟩ := joinCovers .x node2 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
