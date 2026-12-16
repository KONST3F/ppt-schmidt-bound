import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,7/512,49/60,791/960,35/64,75/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/256,13/1024,791/960,133/160,35/64,145/256⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,27/2048,791/960,1589/1920,35/64,285/512⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨27/2048,7/512,791/960,1589/1920,35/64,285/512⟩ := coverOfChecked ⟨decode "DXBTDbbBTbXBTab", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,35/64,285/512⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,285/512,145/256⟩ := coverOfChecked ⟨decode "BTDXBTbbb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,35/64,145/256⟩ := joinCovers .x node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,35/64,145/256⟩ := coverOfChecked ⟨decode "XBDTTDbaBTa", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨13/1024,7/512,791/960,133/160,35/64,145/256⟩ := joinCovers .delta node6 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,35/64,145/256⟩ := joinCovers .beta node1 node8 (by decide +kernel) (by decide +kernel)
private theorem node10 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,145/256,75/128⟩ := coverOfChecked ⟨decode "BTDXBTDbaBTaXba", by decide +kernel⟩
private theorem node11 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,35/64,75/128⟩ := joinCovers .x node9 node10 (by decide +kernel) (by decide +kernel)
theorem frontier146 : LocalCover 1 ⟨3/256,7/512,49/60,133/160,35/64,75/128⟩ := joinCovers .delta node0 node11 (by decide +kernel) (by decide +kernel)
end PPT.Five
