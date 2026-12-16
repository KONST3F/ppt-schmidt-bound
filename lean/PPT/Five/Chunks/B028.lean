import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨0,1/64,49/60,7/8,0,5/16⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨0,1/64,7/8,14/15,0,5/32⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨0,1/128,7/8,217/240,5/32,5/16⟩ := coverOfChecked ⟨decode "XEBTDEXEBaE", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨0,1/128,217/240,14/15,5/32,5/16⟩ := coverOfChecked ⟨decode "XEBDaEE", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨0,1/128,7/8,14/15,5/32,5/16⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨1/128,1/64,7/8,14/15,5/32,5/16⟩ := coverOfChecked ⟨decode "DXEBDEEDEEE", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨0,1/64,7/8,14/15,5/32,5/16⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨0,1/64,7/8,14/15,0,5/16⟩ := joinCovers .x node1 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨0,1/64,49/60,14/15,0,5/16⟩ := joinCovers .delta node0 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨1/64,1/32,49/60,14/15,0,5/16⟩ := coverOfChecked ⟨decode "DEE", by decide +kernel⟩
theorem frontier39 : LocalCover 1 ⟨0,1/32,49/60,14/15,0,5/16⟩ := joinCovers .beta node8 node9 (by decide +kernel) (by decide +kernel)
private theorem node11 : LocalCover 1 ⟨0,1/128,49/60,203/240,5/16,15/32⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node12 : LocalCover 1 ⟨0,1/128,203/240,7/8,5/16,25/64⟩ := coverOfChecked ⟨decode "BTDTXEBTT", by decide +kernel⟩
private theorem node13 : LocalCover 1 ⟨0,1/128,203/240,7/8,25/64,15/32⟩ := coverOfChecked ⟨decode "BTDTXBTTT", by decide +kernel⟩
private theorem node14 : LocalCover 1 ⟨0,1/128,203/240,7/8,5/16,15/32⟩ := joinCovers .x node12 node13 (by decide +kernel) (by decide +kernel)
theorem frontier40 : LocalCover 1 ⟨0,1/128,49/60,7/8,5/16,15/32⟩ := joinCovers .delta node11 node14 (by decide +kernel) (by decide +kernel)
theorem frontier41 : LocalCover 1 ⟨1/128,1/64,49/60,203/240,5/16,25/64⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
end PPT.Five
