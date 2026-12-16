import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,29/2048,791/960,1057/1280,125/256,255/512⟩ := coverOfChecked ⟨decode "XBDbbbBDbbDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,29/2048,1057/1280,1589/1920,125/256,255/512⟩ := coverOfChecked ⟨decode "XBbbBDbab", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,29/2048,791/960,1589/1920,125/256,255/512⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨29/2048,15/1024,791/960,1589/1920,125/256,255/512⟩ := coverOfChecked ⟨decode "DXbbXbb", by decide +kernel⟩
theorem frontier84 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,125/256,255/512⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
