import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,1/64,133/160,161/192,55/128,115/256⟩ := coverOfChecked ⟨decode "BDaaDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,1/64,133/160,161/192,115/256,15/32⟩ := coverOfChecked ⟨decode "BDXaBbaXabDXaab", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,1/64,133/160,161/192,55/128,15/32⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨7/512,1/64,161/192,203/240,55/128,115/256⟩ := coverOfChecked ⟨decode "BDaaDaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨7/512,1/64,161/192,203/240,115/256,15/32⟩ := coverOfChecked ⟨decode "BDXaaaDaa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨7/512,1/64,161/192,203/240,55/128,15/32⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier53 : LocalCover 1 ⟨7/512,1/64,133/160,203/240,55/128,15/32⟩ := joinCovers .delta node2 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
