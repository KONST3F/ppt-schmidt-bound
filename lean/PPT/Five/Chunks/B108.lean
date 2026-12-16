import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,13/1024,133/160,161/192,135/256,35/64⟩ := coverOfChecked ⟨decode "DXBTTTXBTDTaBTa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,135/256,35/64⟩ := coverOfChecked ⟨decode "XBDXaaaDaaBDaaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,7/512,1603/1920,161/192,135/256,35/64⟩ := coverOfChecked ⟨decode "Xaa", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨13/1024,7/512,133/160,161/192,135/256,35/64⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier142 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,135/256,35/64⟩ := joinCovers .beta node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨3/256,13/1024,161/192,203/240,65/128,135/256⟩ := coverOfChecked ⟨decode "DXBDTaaBaaa", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨13/1024,7/512,161/192,203/240,65/128,135/256⟩ := coverOfChecked ⟨decode "DXaaa", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨3/256,7/512,161/192,203/240,65/128,135/256⟩ := joinCovers .beta node5 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨3/256,7/512,161/192,203/240,135/256,35/64⟩ := coverOfChecked ⟨decode "BDXaaaa", by decide +kernel⟩
theorem frontier143 : LocalCover 1 ⟨3/256,7/512,161/192,203/240,65/128,35/64⟩ := joinCovers .x node7 node8 (by decide +kernel) (by decide +kernel)
end PPT.Five
