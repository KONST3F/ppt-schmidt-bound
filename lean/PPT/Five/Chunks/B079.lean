import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,29/2048,105/128,3157/3840,265/512,135/256⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,57/4096,3157/3840,791/960,265/512,535/1024⟩ := coverOfChecked ⟨decode "DbXBbbBbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨57/4096,29/2048,3157/3840,791/960,265/512,535/1024⟩ := coverOfChecked ⟨decode "DXBbbBbbXbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨7/512,29/2048,3157/3840,791/960,265/512,535/1024⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨7/512,57/4096,3157/3840,791/960,535/1024,135/256⟩ := coverOfChecked ⟨decode "DbXBbbBbb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨57/4096,29/2048,3157/3840,791/960,535/1024,135/256⟩ := coverOfChecked ⟨decode "DXBbbBbbXbb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨7/512,29/2048,3157/3840,791/960,535/1024,135/256⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨7/512,29/2048,3157/3840,791/960,265/512,135/256⟩ := joinCovers .x node3 node6 (by decide +kernel) (by decide +kernel)
theorem frontier108 : LocalCover 1 ⟨7/512,29/2048,105/128,791/960,265/512,135/256⟩ := joinCovers .delta node0 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
