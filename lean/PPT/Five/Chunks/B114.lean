import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,15/1024,49/60,105/128,145/256,75/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,15/1024,105/128,791/960,145/256,75/128⟩ := coverOfChecked ⟨decode "XBDbbDXbaaBDbac", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,15/1024,49/60,791/960,145/256,75/128⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,145/256,295/512⟩ := coverOfChecked ⟨decode "BDbXbbDXbbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,295/512,75/128⟩ := coverOfChecked ⟨decode "BDbbDba", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,145/256,75/128⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,145/256,75/128⟩ := coverOfChecked ⟨decode "XBDbaab", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨15/1024,1/64,49/60,791/960,145/256,75/128⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier150 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,145/256,75/128⟩ := joinCovers .beta node2 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
