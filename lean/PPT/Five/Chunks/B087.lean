import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,29/2048,105/128,3157/3840,275/512,35/64⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,29/2048,3157/3840,791/960,275/512,555/1024⟩ := coverOfChecked ⟨decode "BDbXbbDXbbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,29/2048,3157/3840,791/960,555/1024,35/64⟩ := coverOfChecked ⟨decode "BDbXbbDXbbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨7/512,29/2048,3157/3840,791/960,275/512,35/64⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨7/512,29/2048,105/128,791/960,275/512,35/64⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨29/2048,15/1024,105/128,3157/3840,275/512,35/64⟩ := coverOfChecked ⟨decode "XBcDcbBcDcb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨29/2048,15/1024,3157/3840,791/960,275/512,35/64⟩ := coverOfChecked ⟨decode "XBDbbDbaBDbbb", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨29/2048,15/1024,105/128,791/960,275/512,35/64⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier117 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,275/512,35/64⟩ := joinCovers .beta node4 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
