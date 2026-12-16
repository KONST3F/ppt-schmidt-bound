import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,17/1024,259/320,1561/1920,35/64,145/256⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,35/64,285/512⟩ := coverOfChecked ⟨decode "BDbXBbcBbcDdXcb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,285/512,145/256⟩ := coverOfChecked ⟨decode "BDbXBbbcDdXbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,35/64,145/256⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨1/64,17/1024,259/320,49/60,35/64,145/256⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨17/1024,9/512,259/320,1561/1920,35/64,145/256⟩ := coverOfChecked ⟨decode "XBcDcXbbBcDcc", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨17/1024,9/512,1561/1920,49/60,35/64,285/512⟩ := coverOfChecked ⟨decode "BDXbbbDbb", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨17/1024,9/512,1561/1920,49/60,285/512,145/256⟩ := coverOfChecked ⟨decode "BDcbDba", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨17/1024,9/512,1561/1920,49/60,35/64,145/256⟩ := joinCovers .x node6 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨17/1024,9/512,259/320,49/60,35/64,145/256⟩ := joinCovers .delta node5 node8 (by decide +kernel) (by decide +kernel)
theorem frontier23 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,35/64,145/256⟩ := joinCovers .beta node4 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
