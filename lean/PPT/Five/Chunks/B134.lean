import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,9/512,133/160,161/192,15/32,65/128⟩ := coverOfChecked ⟨decode "XBDbaDaaBDbaDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,9/512,161/192,203/240,15/32,65/128⟩ := coverOfChecked ⟨decode "XBaaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/64,9/512,133/160,203/240,15/32,65/128⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨9/512,5/256,133/160,203/240,15/32,65/128⟩ := coverOfChecked ⟨decode "DXBaaaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨1/64,5/256,133/160,203/240,15/32,65/128⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨1/64,5/256,133/160,203/240,65/128,35/64⟩ := coverOfChecked ⟨decode "BDXBDaaaaaDaE", by decide +kernel⟩
theorem frontier177 : LocalCover 1 ⟨1/64,5/256,133/160,203/240,15/32,35/64⟩ := joinCovers .x node4 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
