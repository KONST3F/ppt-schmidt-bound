import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨9/512,5/256,77/96,259/320,15/32,65/128⟩ := coverOfChecked ⟨decode "XBdbBDbXbcDcc", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨9/512,5/256,259/320,49/60,15/32,125/256⟩ := coverOfChecked ⟨decode "BDbbDaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨9/512,5/256,259/320,49/60,125/256,65/128⟩ := coverOfChecked ⟨decode "BDXbcXbbDcc", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨9/512,5/256,259/320,49/60,15/32,65/128⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier9 : LocalCover 1 ⟨9/512,5/256,77/96,49/60,15/32,65/128⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
theorem frontier10 : LocalCover 1 ⟨1/64,9/512,77/96,259/320,65/128,35/64⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
end PPT.Five
