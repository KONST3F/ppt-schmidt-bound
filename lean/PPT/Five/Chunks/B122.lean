import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,5/256,49/60,133/160,25/64,55/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,9/512,49/60,791/960,55/128,15/32⟩ := coverOfChecked ⟨decode "XaBDaaDaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨1/64,9/512,791/960,133/160,55/128,15/32⟩ := coverOfChecked ⟨decode "XbBDaaDaa", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/64,9/512,49/60,133/160,55/128,15/32⟩ := joinCovers .delta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨9/512,5/256,49/60,133/160,55/128,15/32⟩ := coverOfChecked ⟨decode "DXacXaBba", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨1/64,5/256,49/60,133/160,55/128,15/32⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier162 : LocalCover 1 ⟨1/64,5/256,49/60,133/160,25/64,15/32⟩ := joinCovers .x node0 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
