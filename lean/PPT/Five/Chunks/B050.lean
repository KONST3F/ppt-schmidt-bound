import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,27/2048,791/960,1057/1280,125/256,255/512⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,27/2048,1057/1280,1589/1920,125/256,505/1024⟩ := coverOfChecked ⟨decode "BTDXbbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,27/2048,1057/1280,1589/1920,505/1024,255/512⟩ := coverOfChecked ⟨decode "BTDXbBTbXbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨13/1024,27/2048,1057/1280,1589/1920,125/256,255/512⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨13/1024,27/2048,791/960,1589/1920,125/256,255/512⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,125/256,505/1024⟩ := coverOfChecked ⟨decode "BDbbDbb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,505/1024,255/512⟩ := coverOfChecked ⟨decode "BDbXbbDXbbb", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,125/256,255/512⟩ := joinCovers .x node5 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,125/256,505/1024⟩ := coverOfChecked ⟨decode "BDbbDbb", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,505/1024,255/512⟩ := coverOfChecked ⟨decode "BDXbbbDbb", by decide +kernel⟩
private theorem node10 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,125/256,255/512⟩ := joinCovers .x node8 node9 (by decide +kernel) (by decide +kernel)
private theorem node11 : LocalCover 1 ⟨27/2048,7/512,791/960,1589/1920,125/256,255/512⟩ := joinCovers .delta node7 node10 (by decide +kernel) (by decide +kernel)
theorem frontier71 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,125/256,255/512⟩ := joinCovers .beta node4 node11 (by decide +kernel) (by decide +kernel)
end PPT.Five
