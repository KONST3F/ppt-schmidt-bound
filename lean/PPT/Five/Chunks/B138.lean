import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/128,1/32,49/60,203/240,15/32,35/64⟩ := coverOfChecked ⟨decode "BDXBDaabBaaEDaE", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/128,1/32,49/60,203/240,35/64,5/8⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/128,1/32,49/60,203/240,15/32,5/8⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨3/128,1/32,203/240,7/8,15/32,5/8⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier185 : LocalCover 1 ⟨3/128,1/32,49/60,7/8,15/32,5/8⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
theorem frontier186 : LocalCover 1 ⟨1/64,1/32,7/8,14/15,5/16,5/8⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier187 : LocalCover 1 ⟨1/32,1/16,7/10,49/60,0,5/16⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨1/32,3/64,7/10,91/120,5/16,15/32⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨1/32,3/64,7/10,91/120,15/32,5/8⟩ := coverOfChecked ⟨decode "BfDbXfBDcXbcDdd", by decide +kernel⟩
theorem frontier188 : LocalCover 1 ⟨1/32,3/64,7/10,91/120,5/16,5/8⟩ := joinCovers .x node7 node8 (by decide +kernel) (by decide +kernel)
theorem frontier189 : LocalCover 1 ⟨1/32,3/64,91/120,49/60,5/16,15/32⟩ := coverOfChecked ⟨decode "BDaXEBDaacDab", by decide +kernel⟩
end PPT.Five
