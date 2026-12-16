import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,637/768,125/256,255/512⟩ := coverOfChecked ⟨decode "XBDTTDbbBTDXbbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,27/2048,637/768,133/160,125/256,255/512⟩ := coverOfChecked ⟨decode "XBDbbDbaBDTbDba", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,27/2048,1589/1920,133/160,125/256,255/512⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨27/2048,7/512,1589/1920,637/768,125/256,255/512⟩ := coverOfChecked ⟨decode "XBDbabBDbbDba", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨27/2048,7/512,637/768,133/160,125/256,255/512⟩ := coverOfChecked ⟨decode "XBbaBbb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨27/2048,7/512,1589/1920,133/160,125/256,255/512⟩ := joinCovers .delta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier75 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,125/256,255/512⟩ := joinCovers .beta node2 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
