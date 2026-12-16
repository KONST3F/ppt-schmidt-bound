import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,29/2048,791/960,1057/1280,265/512,535/1024⟩ := coverOfChecked ⟨decode "BDXccXbbDXbbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,29/2048,791/960,1057/1280,535/1024,135/256⟩ := coverOfChecked ⟨decode "BDXbbXbbDcb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,29/2048,791/960,1057/1280,265/512,135/256⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨7/512,29/2048,1057/1280,1589/1920,265/512,135/256⟩ := coverOfChecked ⟨decode "XBDbbDbaBDbbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨7/512,29/2048,791/960,1589/1920,265/512,135/256⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨29/2048,15/1024,791/960,1589/1920,265/512,135/256⟩ := coverOfChecked ⟨decode "DXBDbbbBDbbbXbb", by decide +kernel⟩
theorem frontier122 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,265/512,135/256⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
