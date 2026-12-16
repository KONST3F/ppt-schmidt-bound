import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/16,3/32,7/15,7/10,0,5/8⟩ := coverOfChecked ⟨decode "DEXEBDaiDad", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/32,1/8,7/15,7/10,0,5/8⟩ := coverOfChecked ⟨decode "DEXEBDaEE", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/16,1/8,7/15,7/10,0,5/8⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨1/16,3/32,7/15,7/12,5/8,5/4⟩ := coverOfChecked ⟨decode "a", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/16,3/32,7/12,7/10,5/8,15/16⟩ := coverOfChecked ⟨decode "BDbXBgggDeE", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/16,3/32,7/12,7/10,15/16,5/4⟩ := coverOfChecked ⟨decode "BDbEE", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨1/16,3/32,7/12,7/10,5/8,5/4⟩ := joinCovers .x node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨1/16,3/32,7/15,7/10,5/8,5/4⟩ := joinCovers .delta node3 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨3/32,1/8,7/15,7/10,5/8,5/4⟩ := coverOfChecked ⟨decode "DhE", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨1/16,1/8,7/15,7/10,5/8,5/4⟩ := joinCovers .beta node7 node8 (by decide +kernel) (by decide +kernel)
theorem frontier204 : LocalCover 1 ⟨1/16,1/8,7/15,7/10,0,5/4⟩ := joinCovers .x node2 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
