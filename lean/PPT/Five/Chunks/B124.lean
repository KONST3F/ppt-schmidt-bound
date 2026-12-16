import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨5/256,3/128,49/60,133/160,25/64,15/32⟩ := coverOfChecked ⟨decode "XaBDXaaXaaDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨5/256,3/128,133/160,203/240,25/64,15/32⟩ := coverOfChecked ⟨decode "XBDaaaBDaaDaa", by decide +kernel⟩
theorem frontier164 : LocalCover 1 ⟨5/256,3/128,49/60,203/240,25/64,15/32⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨1/64,3/128,203/240,7/8,5/16,25/64⟩ := coverOfChecked ⟨decode "BDaaDaE", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/64,5/256,203/240,413/480,25/64,55/128⟩ := coverOfChecked ⟨decode "BDXaaaDaa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/64,5/256,203/240,413/480,55/128,15/32⟩ := coverOfChecked ⟨decode "BDXaaEa", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨1/64,5/256,203/240,413/480,25/64,15/32⟩ := joinCovers .x node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨1/64,5/256,413/480,7/8,25/64,15/32⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨1/64,5/256,203/240,7/8,25/64,15/32⟩ := joinCovers .delta node6 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨5/256,3/128,203/240,7/8,25/64,15/32⟩ := coverOfChecked ⟨decode "DaE", by decide +kernel⟩
private theorem node10 : LocalCover 1 ⟨1/64,3/128,203/240,7/8,25/64,15/32⟩ := joinCovers .beta node8 node9 (by decide +kernel) (by decide +kernel)
theorem frontier165 : LocalCover 1 ⟨1/64,3/128,203/240,7/8,5/16,15/32⟩ := joinCovers .x node3 node10 (by decide +kernel) (by decide +kernel)
end PPT.Five
