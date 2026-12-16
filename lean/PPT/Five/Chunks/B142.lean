import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,5/256,63/80,77/96,5/8,45/64⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,9/512,77/96,49/60,5/8,85/128⟩ := coverOfChecked ⟨decode "DbXBDaaaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨9/512,5/256,77/96,49/60,5/8,85/128⟩ := coverOfChecked ⟨decode "DXBDbabba", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/64,5/256,77/96,49/60,5/8,85/128⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨1/64,5/256,77/96,49/60,85/128,45/64⟩ := coverOfChecked ⟨decode "BDbEa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/64,5/256,77/96,49/60,5/8,45/64⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨1/64,5/256,63/80,49/60,5/8,45/64⟩ := joinCovers .delta node0 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨5/256,3/128,63/80,77/96,5/8,85/128⟩ := coverOfChecked ⟨decode "BDbXBcddDdXba", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨5/256,3/128,63/80,77/96,85/128,45/64⟩ := coverOfChecked ⟨decode "BDbaDbE", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨5/256,3/128,63/80,77/96,5/8,45/64⟩ := joinCovers .x node7 node8 (by decide +kernel) (by decide +kernel)
private theorem node10 : LocalCover 1 ⟨5/256,3/128,77/96,49/60,5/8,45/64⟩ := coverOfChecked ⟨decode "XBDbEaE", by decide +kernel⟩
private theorem node11 : LocalCover 1 ⟨5/256,3/128,63/80,49/60,5/8,45/64⟩ := joinCovers .delta node9 node10 (by decide +kernel) (by decide +kernel)
theorem frontier197 : LocalCover 1 ⟨1/64,3/128,63/80,49/60,5/8,45/64⟩ := joinCovers .beta node6 node11 (by decide +kernel) (by decide +kernel)
end PPT.Five
