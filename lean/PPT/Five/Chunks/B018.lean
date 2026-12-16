import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,9/512,77/96,259/320,75/128,5/8⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,17/1024,259/320,49/60,75/128,155/256⟩ := coverOfChecked ⟨decode "DbXBDbabb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨17/1024,9/512,259/320,49/60,75/128,155/256⟩ := coverOfChecked ⟨decode "DXBcbcc", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,75/128,155/256⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,155/256,5/8⟩ := coverOfChecked ⟨decode "BDbbDba", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/64,9/512,259/320,49/60,75/128,5/8⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨1/64,9/512,77/96,49/60,75/128,5/8⟩ := joinCovers .delta node0 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨9/512,5/256,77/96,259/320,75/128,155/256⟩ := coverOfChecked ⟨decode "BDbXBccdDdXbb", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨9/512,5/256,77/96,259/320,155/256,5/8⟩ := coverOfChecked ⟨decode "BDbdDda", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨9/512,5/256,77/96,259/320,75/128,5/8⟩ := joinCovers .x node7 node8 (by decide +kernel) (by decide +kernel)
private theorem node10 : LocalCover 1 ⟨9/512,5/256,259/320,49/60,75/128,5/8⟩ := coverOfChecked ⟨decode "XBDXbaaDaaBba", by decide +kernel⟩
private theorem node11 : LocalCover 1 ⟨9/512,5/256,77/96,49/60,75/128,5/8⟩ := joinCovers .delta node9 node10 (by decide +kernel) (by decide +kernel)
theorem frontier27 : LocalCover 1 ⟨1/64,5/256,77/96,49/60,75/128,5/8⟩ := joinCovers .beta node6 node11 (by decide +kernel) (by decide +kernel)
end PPT.Five
