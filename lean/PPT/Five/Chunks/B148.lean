import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/16,3/32,7/10,14/15,0,5/8⟩ := coverOfChecked ⟨decode "DXEBDXEBDaEEEEE", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/32,1/8,7/10,14/15,0,5/8⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/16,1/8,7/10,14/15,0,5/8⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨1/16,1/8,7/10,14/15,5/8,5/4⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier205 : LocalCover 1 ⟨1/16,1/8,7/10,14/15,0,5/4⟩ := joinCovers .x node2 node3 (by decide +kernel) (by decide +kernel)
theorem frontier206 : LocalCover 1 ⟨0,1/8,7/15,14/15,5/4,5/2⟩ := coverOfChecked ⟨decode "BDgEDXBEEEE", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨1/8,1/4,0,7/15,0,5/4⟩ := coverOfChecked ⟨decode "BDaXEBdqDEE", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨1/8,1/4,0,7/15,5/4,5/2⟩ := coverOfChecked ⟨decode "BDEEE", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨1/8,1/4,0,7/15,0,5/2⟩ := joinCovers .x node6 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨1/8,1/4,7/15,14/15,0,5/2⟩ := coverOfChecked ⟨decode "XBDXBDEEEEEEE", by decide +kernel⟩
theorem frontier207 : LocalCover 1 ⟨1/8,1/4,0,14/15,0,5/2⟩ := joinCovers .delta node8 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
