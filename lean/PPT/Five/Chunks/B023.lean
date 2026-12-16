import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/128,7/256,91/120,371/480,35/64,5/8⟩ := coverOfChecked ⟨decode "a", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/128,7/256,371/480,63/80,35/64,75/128⟩ := coverOfChecked ⟨decode "BcDbXeBdc", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/128,7/256,371/480,63/80,75/128,5/8⟩ := coverOfChecked ⟨decode "BcDbXBdcf", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨3/128,7/256,371/480,63/80,35/64,5/8⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨3/128,7/256,91/120,63/80,35/64,5/8⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨7/256,1/32,91/120,371/480,35/64,5/8⟩ := coverOfChecked ⟨decode "c", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨7/256,1/32,371/480,63/80,35/64,75/128⟩ := coverOfChecked ⟨decode "BDeXbcDdc", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨7/256,1/32,371/480,63/80,75/128,5/8⟩ := coverOfChecked ⟨decode "BDeXcbDeb", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨7/256,1/32,371/480,63/80,35/64,5/8⟩ := joinCovers .x node6 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨7/256,1/32,91/120,63/80,35/64,5/8⟩ := joinCovers .delta node5 node8 (by decide +kernel) (by decide +kernel)
theorem frontier33 : LocalCover 1 ⟨3/128,1/32,91/120,63/80,35/64,5/8⟩ := joinCovers .beta node4 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
