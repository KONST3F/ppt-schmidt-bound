import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/128,3/256,7/8,217/240,5/16,25/64⟩ := coverOfChecked ⟨decode "DXBDaaaBDXaaEaE", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/256,1/64,7/8,217/240,5/16,25/64⟩ := coverOfChecked ⟨decode "DEE", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/128,1/64,7/8,217/240,5/16,25/64⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨1/128,1/64,7/8,217/240,25/64,15/32⟩ := coverOfChecked ⟨decode "BDXBaEEEE", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/128,1/64,7/8,217/240,5/16,15/32⟩ := joinCovers .x node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨1/128,1/64,217/240,14/15,5/16,15/32⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier159 : LocalCover 1 ⟨1/128,1/64,7/8,14/15,5/16,15/32⟩ := joinCovers .delta node4 node5 (by decide +kernel) (by decide +kernel)
theorem frontier160 : LocalCover 1 ⟨0,1/64,7/8,14/15,15/32,5/8⟩ := coverOfChecked ⟨decode "BDXBTEEEE", by decide +kernel⟩
theorem frontier161 : LocalCover 1 ⟨1/64,3/128,49/60,203/240,5/16,25/64⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
end PPT.Five
