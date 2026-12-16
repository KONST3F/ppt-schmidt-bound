import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/32,5/128,91/120,63/80,15/32,35/64⟩ := coverOfChecked ⟨decode "BDXadXbBdbDdXab", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/32,9/256,91/120,371/480,35/64,5/8⟩ := coverOfChecked ⟨decode "XBfeBfDcb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/32,9/256,371/480,63/80,35/64,5/8⟩ := coverOfChecked ⟨decode "XBDbbdBDbab", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/32,9/256,91/120,63/80,35/64,5/8⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨9/256,5/128,91/120,63/80,35/64,5/8⟩ := coverOfChecked ⟨decode "DXefe", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/32,5/128,91/120,63/80,35/64,5/8⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨1/32,5/128,91/120,63/80,15/32,5/8⟩ := joinCovers .x node0 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨1/32,5/128,63/80,49/60,15/32,35/64⟩ := coverOfChecked ⟨decode "BDXbBcaaDbE", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨1/32,5/128,63/80,49/60,35/64,5/8⟩ := coverOfChecked ⟨decode "BDbEE", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨1/32,5/128,63/80,49/60,15/32,5/8⟩ := joinCovers .x node7 node8 (by decide +kernel) (by decide +kernel)
theorem frontier190 : LocalCover 1 ⟨1/32,5/128,91/120,49/60,15/32,5/8⟩ := joinCovers .delta node6 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
