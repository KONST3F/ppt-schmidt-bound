import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨27/2048,55/4096,791/960,1057/1280,265/512,535/1024⟩ := coverOfChecked ⟨decode "DbXBTDbbBTDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨55/4096,7/512,791/960,1267/1536,265/512,535/1024⟩ := coverOfChecked ⟨decode "XBbDbbBbDbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨55/4096,7/512,1267/1536,1057/1280,265/512,535/1024⟩ := coverOfChecked ⟨decode "XBbbBbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨55/4096,7/512,791/960,1057/1280,265/512,535/1024⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier94 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,265/512,535/1024⟩ := joinCovers .beta node0 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
