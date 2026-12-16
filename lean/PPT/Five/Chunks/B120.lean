import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨0,1/256,7/8,217/240,5/16,25/64⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/256,1/128,7/8,427/480,5/16,45/128⟩ := coverOfChecked ⟨decode "BTDaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/256,1/128,7/8,427/480,45/128,25/64⟩ := coverOfChecked ⟨decode "BTDXBTaBTaa", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/256,1/128,7/8,427/480,5/16,25/64⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨1/256,1/128,427/480,217/240,5/16,25/64⟩ := coverOfChecked ⟨decode "XBDTEEE", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/256,1/128,7/8,217/240,5/16,25/64⟩ := joinCovers .delta node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨0,1/128,7/8,217/240,5/16,25/64⟩ := joinCovers .beta node0 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨0,1/256,7/8,217/240,25/64,15/32⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨1/256,1/128,7/8,217/240,25/64,15/32⟩ := coverOfChecked ⟨decode "DXBTDXBTaaEBTEE", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨0,1/128,7/8,217/240,25/64,15/32⟩ := joinCovers .beta node7 node8 (by decide +kernel) (by decide +kernel)
private theorem node10 : LocalCover 1 ⟨0,1/128,7/8,217/240,5/16,15/32⟩ := joinCovers .x node6 node9 (by decide +kernel) (by decide +kernel)
private theorem node11 : LocalCover 1 ⟨0,1/128,217/240,14/15,5/16,15/32⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier158 : LocalCover 1 ⟨0,1/128,7/8,14/15,5/16,15/32⟩ := joinCovers .delta node10 node11 (by decide +kernel) (by decide +kernel)
end PPT.Five
