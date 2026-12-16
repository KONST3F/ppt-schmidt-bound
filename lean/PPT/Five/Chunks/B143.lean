import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier198 : LocalCover 1 ⟨1/64,3/128,63/80,49/60,45/64,25/32⟩ := coverOfChecked ⟨decode "BDbEDaE", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/128,7/256,91/120,63/80,5/8,45/64⟩ := coverOfChecked ⟨decode "DaXBcDbXcbBcDba", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/256,1/32,91/120,63/80,5/8,45/64⟩ := coverOfChecked ⟨decode "DcXBDebDbad", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨3/128,1/32,91/120,63/80,5/8,45/64⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨3/128,1/32,91/120,63/80,45/64,25/32⟩ := coverOfChecked ⟨decode "BDaXBcaEDcE", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨3/128,1/32,91/120,63/80,5/8,25/32⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨3/128,1/32,63/80,49/60,5/8,25/32⟩ := coverOfChecked ⟨decode "XBDXBDXcaabaEbE", by decide +kernel⟩
theorem frontier199 : LocalCover 1 ⟨3/128,1/32,91/120,49/60,5/8,25/32⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
end PPT.Five
