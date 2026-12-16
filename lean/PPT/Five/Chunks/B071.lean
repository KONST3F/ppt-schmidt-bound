import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,637/768,65/128,525/1024⟩ := coverOfChecked ⟨decode "BTDXbBTbXbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,637/768,525/1024,265/512⟩ := coverOfChecked ⟨decode "BTDXBTTTXbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,637/768,65/128,265/512⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨13/1024,27/2048,637/768,133/160,65/128,265/512⟩ := coverOfChecked ⟨decode "XBTDbaBTDba", by decide +kernel⟩
theorem frontier97 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,133/160,65/128,265/512⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
