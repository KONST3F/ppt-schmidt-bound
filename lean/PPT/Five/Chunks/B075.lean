import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,27/2048,791/960,1589/1920,275/512,35/64⟩ := coverOfChecked ⟨decode "T", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨27/2048,7/512,791/960,1057/1280,275/512,35/64⟩ := coverOfChecked ⟨decode "XBTDXbbbBTDXbbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨27/2048,7/512,1057/1280,1589/1920,275/512,35/64⟩ := coverOfChecked ⟨decode "XBDTbDbaBDTTb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨27/2048,7/512,791/960,1589/1920,275/512,35/64⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier103 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,275/512,35/64⟩ := joinCovers .beta node0 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
