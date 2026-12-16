import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨15/1024,31/2048,49/60,105/128,35/64,285/512⟩ := coverOfChecked ⟨decode "DbXBcDbbBcc", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨31/2048,1/64,49/60,105/128,35/64,285/512⟩ := coverOfChecked ⟨decode "DXBbDbbBbcXBbbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,35/64,285/512⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨15/1024,31/2048,49/60,105/128,285/512,145/256⟩ := coverOfChecked ⟨decode "DbXBcbc", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨31/2048,1/64,49/60,105/128,285/512,145/256⟩ := coverOfChecked ⟨decode "DXBbbcXbb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,285/512,145/256⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier148 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,35/64,145/256⟩ := joinCovers .x node2 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
