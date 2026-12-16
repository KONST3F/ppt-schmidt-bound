import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,15/32,245/512⟩ := coverOfChecked ⟨decode "BDbbDaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,245/512,125/256⟩ := coverOfChecked ⟨decode "BDXbbXbbDbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,15/32,125/256⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,15/32,245/512⟩ := coverOfChecked ⟨decode "BDbaDaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,245/512,125/256⟩ := coverOfChecked ⟨decode "BDXabbDba", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,15/32,125/256⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨7/512,15/1024,791/960,133/160,15/32,125/256⟩ := joinCovers .delta node2 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨15/1024,1/64,791/960,1589/1920,15/32,125/256⟩ := coverOfChecked ⟨decode "XBbaBDbaDaa", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨15/1024,1/64,1589/1920,133/160,15/32,125/256⟩ := coverOfChecked ⟨decode "XbBDaab", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨15/1024,1/64,791/960,133/160,15/32,125/256⟩ := joinCovers .delta node7 node8 (by decide +kernel) (by decide +kernel)
theorem frontier83 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,15/32,125/256⟩ := joinCovers .beta node6 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
