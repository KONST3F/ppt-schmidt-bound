import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨27/2048,55/4096,791/960,1057/1280,135/256,545/1024⟩ := coverOfChecked ⟨decode "DTXBTDTTBTT", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨55/4096,7/512,791/960,1057/1280,135/256,545/1024⟩ := coverOfChecked ⟨decode "DXBbcBbbXbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,135/256,545/1024⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,545/1024,275/512⟩ := coverOfChecked ⟨decode "BDTTDXBbbBbbXbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,135/256,275/512⟩ := joinCovers .x node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,135/256,545/1024⟩ := coverOfChecked ⟨decode "BDXBTbbXbbDbb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,545/1024,275/512⟩ := coverOfChecked ⟨decode "BDXbbbDbb", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,135/256,275/512⟩ := joinCovers .x node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier102 : LocalCover 1 ⟨27/2048,7/512,791/960,1589/1920,135/256,275/512⟩ := joinCovers .delta node4 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
