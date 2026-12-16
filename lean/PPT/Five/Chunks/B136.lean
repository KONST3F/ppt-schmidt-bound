import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,35/64,285/512⟩ := coverOfChecked ⟨decode "BDXcbcDcb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,285/512,145/256⟩ := coverOfChecked ⟨decode "BDXbbbDba", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/64,17/1024,49/60,105/128,35/64,145/256⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨1/64,17/1024,105/128,791/960,35/64,145/256⟩ := coverOfChecked ⟨decode "XBDbabb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/64,17/1024,49/60,791/960,35/64,145/256⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨17/1024,9/512,49/60,791/960,35/64,145/256⟩ := coverOfChecked ⟨decode "DXBDbabbc", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨1/64,9/512,49/60,791/960,35/64,145/256⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨1/64,9/512,49/60,791/960,145/256,75/128⟩ := coverOfChecked ⟨decode "BDXBDbabbbDXbaa", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨1/64,9/512,49/60,791/960,35/64,75/128⟩ := joinCovers .x node6 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨1/64,9/512,791/960,133/160,35/64,75/128⟩ := coverOfChecked ⟨decode "XBDbaaa", by decide +kernel⟩
theorem frontier179 : LocalCover 1 ⟨1/64,9/512,49/60,133/160,35/64,75/128⟩ := joinCovers .delta node8 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
