import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨5/256,11/512,63/80,763/960,35/64,75/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨5/256,11/512,763/960,77/96,35/64,75/128⟩ := coverOfChecked ⟨decode "XBcDcXddBcDcXdc", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨5/256,11/512,63/80,77/96,35/64,75/128⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨11/512,3/128,63/80,763/960,35/64,75/128⟩ := coverOfChecked ⟨decode "d", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨11/512,3/128,763/960,77/96,35/64,145/256⟩ := coverOfChecked ⟨decode "BDXccdDcb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨11/512,3/128,763/960,77/96,145/256,75/128⟩ := coverOfChecked ⟨decode "BDXcccDcb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨11/512,3/128,763/960,77/96,35/64,75/128⟩ := joinCovers .x node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨11/512,3/128,63/80,77/96,35/64,75/128⟩ := joinCovers .delta node3 node6 (by decide +kernel) (by decide +kernel)
theorem frontier28 : LocalCover 1 ⟨5/256,3/128,63/80,77/96,35/64,75/128⟩ := joinCovers .beta node2 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
