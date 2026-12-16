import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,3/128,91/120,63/80,5/16,15/32⟩ := coverOfChecked ⟨decode "a", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,3/128,63/80,49/60,5/16,25/64⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/64,5/256,63/80,77/96,25/64,15/32⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/64,5/256,77/96,49/60,25/64,15/32⟩ := coverOfChecked ⟨decode "XaBDbXaBbbDaXab", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/64,5/256,63/80,49/60,25/64,15/32⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨5/256,3/128,63/80,49/60,25/64,15/32⟩ := coverOfChecked ⟨decode "DbXaBDabDaa", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨1/64,3/128,63/80,49/60,25/64,15/32⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨1/64,3/128,63/80,49/60,5/16,15/32⟩ := joinCovers .x node1 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨1/64,3/128,91/120,49/60,5/16,15/32⟩ := joinCovers .delta node0 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨3/128,1/32,91/120,49/60,5/16,15/32⟩ := coverOfChecked ⟨decode "DaXEBDaXaBcbDab", by decide +kernel⟩
theorem frontier5 : LocalCover 1 ⟨1/64,1/32,91/120,49/60,5/16,15/32⟩ := joinCovers .beta node8 node9 (by decide +kernel) (by decide +kernel)
theorem frontier6 : LocalCover 1 ⟨1/64,3/128,91/120,63/80,15/32,5/8⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
theorem frontier7 : LocalCover 1 ⟨1/64,5/256,63/80,77/96,15/32,35/64⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
end PPT.Five
