import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,15/1024,133/160,1603/1920,15/32,125/256⟩ := coverOfChecked ⟨decode "XBDaabBDaaDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,15/1024,1603/1920,161/192,15/32,125/256⟩ := coverOfChecked ⟨decode "XBbaBDaaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,15/1024,133/160,161/192,15/32,125/256⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨15/1024,1/64,133/160,161/192,15/32,125/256⟩ := coverOfChecked ⟨decode "DXabXaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨7/512,1/64,133/160,161/192,15/32,125/256⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨7/512,15/1024,133/160,1603/1920,125/256,65/128⟩ := coverOfChecked ⟨decode "XBDbaDaaBDbaDaa", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨7/512,15/1024,1603/1920,161/192,125/256,65/128⟩ := coverOfChecked ⟨decode "XBbaBaa", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨7/512,15/1024,133/160,161/192,125/256,65/128⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨15/1024,1/64,133/160,161/192,125/256,65/128⟩ := coverOfChecked ⟨decode "DXbbXaa", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨7/512,1/64,133/160,161/192,125/256,65/128⟩ := joinCovers .beta node7 node8 (by decide +kernel) (by decide +kernel)
theorem frontier138 : LocalCover 1 ⟨7/512,1/64,133/160,161/192,15/32,65/128⟩ := joinCovers .x node4 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
