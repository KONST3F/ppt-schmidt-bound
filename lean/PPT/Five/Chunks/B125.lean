import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨3/128,1/32,49/60,203/240,5/16,25/64⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨3/128,1/32,49/60,203/240,25/64,15/32⟩ := coverOfChecked ⟨decode "BDXaBDaaaXaaDbE", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨3/128,1/32,49/60,203/240,5/16,15/32⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨3/128,1/32,203/240,7/8,5/16,15/32⟩ := coverOfChecked ⟨decode "E", by decide +kernel⟩
theorem frontier166 : LocalCover 1 ⟨3/128,1/32,49/60,7/8,5/16,15/32⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨1/64,17/1024,49/60,791/960,15/32,125/256⟩ := coverOfChecked ⟨decode "DXbBbbXbBbb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨17/1024,9/512,49/60,791/960,15/32,125/256⟩ := coverOfChecked ⟨decode "DXabXaa", by decide +kernel⟩
theorem frontier167 : LocalCover 1 ⟨1/64,9/512,49/60,791/960,15/32,125/256⟩ := joinCovers .beta node5 node6 (by decide +kernel) (by decide +kernel)
end PPT.Five
