import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier45 : LocalCover 1 ⟨3/256,1/64,49/60,133/160,25/64,55/128⟩ := coverOfChecked ⟨decode "BDTab", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/256,7/512,49/60,791/960,55/128,15/32⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,55/128,115/256⟩ := coverOfChecked ⟨decode "BDTXTaDaa", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨3/256,13/1024,791/960,133/160,115/256,15/32⟩ := coverOfChecked ⟨decode "DbXBTDaaBTDTXaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨13/1024,7/512,791/960,1589/1920,115/256,15/32⟩ := coverOfChecked ⟨decode "XbBDbbDaa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨13/1024,7/512,1589/1920,133/160,115/256,15/32⟩ := coverOfChecked ⟨decode "XbBDbaDaa", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨13/1024,7/512,791/960,133/160,115/256,15/32⟩ := joinCovers .delta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,115/256,15/32⟩ := joinCovers .beta node3 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨3/256,7/512,791/960,133/160,55/128,15/32⟩ := joinCovers .x node2 node7 (by decide +kernel) (by decide +kernel)
theorem frontier46 : LocalCover 1 ⟨3/256,7/512,49/60,133/160,55/128,15/32⟩ := joinCovers .delta node1 node8 (by decide +kernel) (by decide +kernel)
end PPT.Five
