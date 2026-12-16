import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,637/768,265/512,135/256⟩ := coverOfChecked ⟨decode "XBTDTbBTDTT", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,27/2048,637/768,133/160,265/512,135/256⟩ := coverOfChecked ⟨decode "XBTDbaBTb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,133/160,265/512,135/256⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨27/2048,7/512,1589/1920,637/768,265/512,135/256⟩ := coverOfChecked ⟨decode "XBDbbDbaBDbab", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨27/2048,7/512,637/768,133/160,265/512,135/256⟩ := coverOfChecked ⟨decode "XBbab", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨27/2048,7/512,1589/1920,133/160,265/512,135/256⟩ := joinCovers .delta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier99 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,265/512,135/256⟩ := joinCovers .beta node2 node5 (by decide +kernel) (by decide +kernel)
theorem frontier100 : LocalCover 1 ⟨3/256,13/1024,791/960,133/160,135/256,35/64⟩ := coverOfChecked ⟨decode "DTT", by decide +kernel⟩
theorem frontier101 : LocalCover 1 ⟨13/1024,27/2048,791/960,1589/1920,135/256,275/512⟩ := coverOfChecked ⟨decode "DTT", by decide +kernel⟩
end PPT.Five
