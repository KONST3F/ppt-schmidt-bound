import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,15/32,245/512⟩ := coverOfChecked ⟨decode "BDXbbXabDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,637/768,245/512,125/256⟩ := coverOfChecked ⟨decode "XBDTbbBDTbDbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,27/2048,637/768,133/160,245/512,125/256⟩ := coverOfChecked ⟨decode "XBbbBDbab", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,133/160,245/512,125/256⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨27/2048,7/512,1589/1920,133/160,245/512,125/256⟩ := coverOfChecked ⟨decode "DXbBbbXbb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,245/512,125/256⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier69 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,15/32,125/256⟩ := joinCovers .x node0 node5 (by decide +kernel) (by decide +kernel)
theorem frontier70 : LocalCover 1 ⟨3/256,13/1024,791/960,133/160,125/256,65/128⟩ := coverOfChecked ⟨decode "DTXBTDTTBTT", by decide +kernel⟩
end PPT.Five
