import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨5/256,21/1024,77/96,259/320,35/64,145/256⟩ := coverOfChecked ⟨decode "DXBdcBdbXcb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨21/1024,11/512,77/96,259/320,35/64,145/256⟩ := coverOfChecked ⟨decode "DXbbc", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨5/256,11/512,77/96,259/320,35/64,145/256⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨5/256,11/512,77/96,259/320,145/256,75/128⟩ := coverOfChecked ⟨decode "BDXBcbcXbbDdb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨5/256,11/512,77/96,259/320,35/64,75/128⟩ := joinCovers .x node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨5/256,11/512,259/320,49/60,35/64,75/128⟩ := coverOfChecked ⟨decode "XBDcaDaaBDbaa", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨5/256,11/512,77/96,49/60,35/64,75/128⟩ := joinCovers .delta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨11/512,3/128,77/96,49/60,35/64,75/128⟩ := coverOfChecked ⟨decode "DXBDbbcBDbabXba", by decide +kernel⟩
theorem frontier30 : LocalCover 1 ⟨5/256,3/128,77/96,49/60,35/64,75/128⟩ := joinCovers .beta node6 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
