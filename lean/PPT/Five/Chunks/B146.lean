import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/32,3/64,7/10,91/120,5/8,25/32⟩ := coverOfChecked ⟨decode "BfDbXBDcdDeaBgE", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/32,3/64,7/10,91/120,25/32,15/16⟩ := coverOfChecked ⟨decode "BfDbE", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/32,3/64,7/10,91/120,5/8,15/16⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨1/32,5/128,91/120,63/80,5/8,25/32⟩ := coverOfChecked ⟨decode "XBDXBfeBdabDcEd", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/32,5/128,63/80,49/60,5/8,25/32⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/32,5/128,91/120,49/60,5/8,25/32⟩ := joinCovers .delta node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨5/128,3/64,91/120,49/60,5/8,25/32⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨1/32,3/64,91/120,49/60,5/8,25/32⟩ := joinCovers .beta node5 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨1/32,3/64,91/120,49/60,25/32,15/16⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨1/32,3/64,91/120,49/60,5/8,15/16⟩ := joinCovers .x node7 node8 (by decide +kernel) (by decide +kernel)
private theorem node10 : LocalCover 1 ⟨1/32,3/64,7/10,49/60,5/8,15/16⟩ := joinCovers .delta node2 node9 (by decide +kernel) (by decide +kernel)
private theorem node11 : LocalCover 1 ⟨3/64,1/16,7/10,49/60,5/8,15/16⟩ := coverOfChecked ⟨decode "DXBDgcDcEEE", by decide +kernel⟩
private theorem node12 : LocalCover 1 ⟨1/32,1/16,7/10,49/60,5/8,15/16⟩ := joinCovers .beta node10 node11 (by decide +kernel) (by decide +kernel)
private theorem node13 : LocalCover 1 ⟨1/32,1/16,7/10,49/60,15/16,5/4⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node14 : LocalCover 1 ⟨1/32,1/16,7/10,49/60,5/8,5/4⟩ := joinCovers .x node12 node13 (by decide +kernel) (by decide +kernel)
private theorem node15 : LocalCover 1 ⟨1/32,1/16,49/60,14/15,5/8,5/4⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier203 : LocalCover 1 ⟨1/32,1/16,7/10,14/15,5/8,5/4⟩ := joinCovers .delta node14 node15 (by decide +kernel) (by decide +kernel)
end PPT.Five
