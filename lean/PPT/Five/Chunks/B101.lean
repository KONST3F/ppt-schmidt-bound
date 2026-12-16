import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,27/2048,133/160,1603/1920,125/256,255/512⟩ := coverOfChecked ⟨decode "DXBDaabBDbabXbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨27/2048,7/512,133/160,1603/1920,125/256,255/512⟩ := coverOfChecked ⟨decode "DXbbXaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,125/256,255/512⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨13/1024,27/2048,133/160,1603/1920,255/512,65/128⟩ := coverOfChecked ⟨decode "DXBDbabBDbabXbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨27/2048,7/512,133/160,1603/1920,255/512,65/128⟩ := coverOfChecked ⟨decode "DXbbb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,255/512,65/128⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier134 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,125/256,65/128⟩ := joinCovers .x node2 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
