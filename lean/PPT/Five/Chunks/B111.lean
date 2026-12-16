import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,15/1024,49/60,105/128,35/64,145/256⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,29/2048,105/128,791/960,35/64,285/512⟩ := coverOfChecked ⟨decode "DbXBDbbDbbBDbbc", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨29/2048,15/1024,105/128,791/960,35/64,285/512⟩ := coverOfChecked ⟨decode "DXBcDbbBccXBbbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,35/64,285/512⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨7/512,29/2048,105/128,791/960,285/512,145/256⟩ := coverOfChecked ⟨decode "DbXBDbabb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨29/2048,15/1024,105/128,791/960,285/512,145/256⟩ := coverOfChecked ⟨decode "DXBcbcc", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,285/512,145/256⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,35/64,145/256⟩ := joinCovers .x node3 node6 (by decide +kernel) (by decide +kernel)
theorem frontier147 : LocalCover 1 ⟨7/512,15/1024,49/60,791/960,35/64,145/256⟩ := joinCovers .delta node0 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
