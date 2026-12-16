import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨0,1/128,49/60,7/8,5/8,25/32⟩ := coverOfChecked ⟨decode "DTT", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/128,3/256,49/60,203/240,5/8,45/64⟩ := coverOfChecked ⟨decode "DTXBTEE", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,1/64,49/60,203/240,5/8,45/64⟩ := coverOfChecked ⟨decode "DXBDTaDbEaE", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/128,1/64,49/60,203/240,5/8,45/64⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨1/128,1/64,49/60,203/240,45/64,25/32⟩ := coverOfChecked ⟨decode "BTE", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/128,1/64,49/60,203/240,5/8,25/32⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨1/128,1/64,203/240,7/8,5/8,25/32⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨1/128,1/64,49/60,7/8,5/8,25/32⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨0,1/64,49/60,7/8,5/8,25/32⟩ := joinCovers .beta node0 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨0,1/64,49/60,7/8,25/32,15/16⟩ := coverOfChecked ⟨decode "BTE", by decide +kernel⟩
private theorem node10 : LocalCover 1 ⟨0,1/64,49/60,7/8,5/8,15/16⟩ := joinCovers .x node8 node9 (by decide +kernel) (by decide +kernel)
private theorem node11 : LocalCover 1 ⟨0,1/64,7/8,14/15,5/8,15/16⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node12 : LocalCover 1 ⟨0,1/64,49/60,14/15,5/8,15/16⟩ := joinCovers .delta node10 node11 (by decide +kernel) (by decide +kernel)
private theorem node13 : LocalCover 1 ⟨1/64,1/32,49/60,14/15,5/8,15/16⟩ := coverOfChecked ⟨decode "DXBDXBDaEEEEEEE", by decide +kernel⟩
private theorem node14 : LocalCover 1 ⟨0,1/32,49/60,14/15,5/8,15/16⟩ := joinCovers .beta node12 node13 (by decide +kernel) (by decide +kernel)
private theorem node15 : LocalCover 1 ⟨0,1/32,49/60,14/15,15/16,5/4⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier202 : LocalCover 1 ⟨0,1/32,49/60,14/15,5/8,5/4⟩ := joinCovers .x node14 node15 (by decide +kernel) (by decide +kernel)
end PPT.Five
