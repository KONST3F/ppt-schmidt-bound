import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/256,7/512,49/60,133/160,75/128,5/8⟩ := coverOfChecked ⟨decode "DbXBTDXbTaBTa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,15/1024,49/60,791/960,75/128,155/256⟩ := coverOfChecked ⟨decode "DbXBbaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨15/1024,1/64,49/60,791/960,75/128,155/256⟩ := coverOfChecked ⟨decode "DXBDbabba", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,75/128,155/256⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,155/256,5/8⟩ := coverOfChecked ⟨decode "BDbaDaa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,75/128,5/8⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
private theorem node6 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,75/128,5/8⟩ := coverOfChecked ⟨decode "XBbaa", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨7/512,1/64,49/60,133/160,75/128,5/8⟩ := joinCovers .delta node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier152 : LocalCover 1 ⟨3/256,1/64,49/60,133/160,75/128,5/8⟩ := joinCovers .beta node0 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
