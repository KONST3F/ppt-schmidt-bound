import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,133/160,135/256,275/512⟩ := coverOfChecked ⟨decode "DXBTTTXBTbBTa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨27/2048,7/512,1589/1920,133/160,135/256,275/512⟩ := coverOfChecked ⟨decode "DXBDbabBbbXaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,135/256,275/512⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,275/512,35/64⟩ := coverOfChecked ⟨decode "BDTXbTDXbaa", by decide +kernel⟩
theorem frontier104 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,135/256,35/64⟩ := joinCovers .x node2 node3 (by decide +kernel) (by decide +kernel)
theorem frontier105 : LocalCover 1 ⟨7/512,15/1024,49/60,105/128,65/128,135/256⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
end PPT.Five
