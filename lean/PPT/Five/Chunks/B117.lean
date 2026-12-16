import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,35/64,145/256⟩ := coverOfChecked ⟨decode "BDTXaTDXaaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,145/256,75/128⟩ := coverOfChecked ⟨decode "BDTTa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,35/64,75/128⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨3/256,7/512,161/192,203/240,35/64,75/128⟩ := coverOfChecked ⟨decode "a", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨3/256,7/512,133/160,203/240,35/64,75/128⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨7/512,1/64,133/160,203/240,35/64,75/128⟩ := coverOfChecked ⟨decode "DXBDaaaaE", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨3/256,1/64,133/160,203/240,35/64,75/128⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨3/256,1/64,133/160,203/240,75/128,5/8⟩ := coverOfChecked ⟨decode "BDaEE", by decide +kernel⟩
theorem frontier153 : LocalCover 1 ⟨3/256,1/64,133/160,203/240,35/64,5/8⟩ := joinCovers .x node6 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
