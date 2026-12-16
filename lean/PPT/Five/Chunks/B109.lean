import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,15/1024,133/160,161/192,65/128,135/256⟩ := coverOfChecked ⟨decode "DXBDaabBDaaaXaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨15/1024,1/64,133/160,161/192,65/128,135/256⟩ := coverOfChecked ⟨decode "DXaaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,1/64,133/160,161/192,65/128,135/256⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨7/512,1/64,133/160,161/192,135/256,35/64⟩ := coverOfChecked ⟨decode "BDXbaaDaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨7/512,1/64,133/160,161/192,65/128,35/64⟩ := joinCovers .x node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨7/512,1/64,161/192,203/240,65/128,35/64⟩ := coverOfChecked ⟨decode "XBDaaaa", by decide +kernel⟩
theorem frontier144 : LocalCover 1 ⟨7/512,1/64,133/160,203/240,65/128,35/64⟩ := joinCovers .delta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨1/128,3/256,49/60,133/160,35/64,5/8⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨1/128,3/256,133/160,203/240,35/64,5/8⟩ := coverOfChecked ⟨decode "XBTDTXBTTTBTDTT", by decide +kernel⟩
theorem frontier145 : LocalCover 1 ⟨1/128,3/256,49/60,203/240,35/64,5/8⟩ := joinCovers .delta node7 node8 (by decide +kernel) (by decide +kernel)
end PPT.Five
