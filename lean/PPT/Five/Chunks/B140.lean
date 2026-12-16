import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier191 : LocalCover 1 ⟨5/128,3/64,91/120,49/60,15/32,5/8⟩ := coverOfChecked ⟨decode "DXBDbbDaaBDfaaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/64,1/16,7/10,91/120,5/16,5/8⟩ := coverOfChecked ⟨decode "XEBDgXcBDbabDfa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/64,1/16,91/120,49/60,5/16,5/8⟩ := coverOfChecked ⟨decode "XBDaEEBDbEE", by decide +kernel⟩
theorem frontier192 : LocalCover 1 ⟨3/64,1/16,7/10,49/60,5/16,5/8⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨1/32,1/16,49/60,14/15,0,5/16⟩ := coverOfChecked ⟨decode "BDEEE", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/32,1/16,49/60,14/15,5/16,5/8⟩ := coverOfChecked ⟨decode "BDXBDbEEEEE", by decide +kernel⟩
theorem frontier193 : LocalCover 1 ⟨1/32,1/16,49/60,14/15,0,5/8⟩ := joinCovers .x node4 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
