import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/128,13/512,63/80,763/960,35/64,75/128⟩ := coverOfChecked ⟨decode "XBDcbeBDccDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/128,13/512,763/960,77/96,35/64,75/128⟩ := coverOfChecked ⟨decode "XBDbbbBdb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/128,13/512,63/80,77/96,35/64,75/128⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨13/512,7/256,63/80,77/96,35/64,75/128⟩ := coverOfChecked ⟨decode "DXddXbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨3/128,7/256,63/80,77/96,35/64,75/128⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨3/128,13/512,63/80,77/96,75/128,5/8⟩ := coverOfChecked ⟨decode "DXBDcbdBebXca", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨13/512,7/256,63/80,77/96,75/128,5/8⟩ := coverOfChecked ⟨decode "DXcba", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨3/128,7/256,63/80,77/96,75/128,5/8⟩ := joinCovers .beta node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier36 : LocalCover 1 ⟨3/128,7/256,63/80,77/96,35/64,5/8⟩ := joinCovers .x node4 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
