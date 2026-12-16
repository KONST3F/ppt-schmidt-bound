import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,637/768,255/512,515/1024⟩ := coverOfChecked ⟨decode "BTDXbbXbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,637/768,515/1024,65/128⟩ := coverOfChecked ⟨decode "BTDXbbXbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,637/768,255/512,65/128⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨13/1024,27/2048,637/768,133/160,255/512,65/128⟩ := coverOfChecked ⟨decode "XBDTbDbbBDTTDbb", by decide +kernel⟩
theorem frontier76 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,133/160,255/512,65/128⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
