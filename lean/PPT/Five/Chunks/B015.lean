import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,17/1024,259/320,1561/1920,145/256,75/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,145/256,295/512⟩ := coverOfChecked ⟨decode "BDbXbbDdb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,295/512,75/128⟩ := coverOfChecked ⟨decode "BDbbDba", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,145/256,75/128⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨1/64,17/1024,259/320,49/60,145/256,75/128⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨17/1024,9/512,259/320,1561/1920,145/256,75/128⟩ := coverOfChecked ⟨decode "XBcDcbBcDbb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨17/1024,9/512,1561/1920,49/60,145/256,75/128⟩ := coverOfChecked ⟨decode "XBDbabc", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨17/1024,9/512,259/320,49/60,145/256,75/128⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier24 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,145/256,75/128⟩ := joinCovers .beta node4 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
