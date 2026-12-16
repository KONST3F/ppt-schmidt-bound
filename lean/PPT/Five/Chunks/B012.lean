import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨5/256,11/512,77/96,259/320,65/128,135/256⟩ := coverOfChecked ⟨decode "BDXbcXbbDcb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨5/256,11/512,77/96,259/320,135/256,35/64⟩ := coverOfChecked ⟨decode "BDXdBdbXccDXbbc", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨5/256,11/512,77/96,259/320,65/128,35/64⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨5/256,11/512,259/320,49/60,65/128,135/256⟩ := coverOfChecked ⟨decode "BDdbDba", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨5/256,11/512,259/320,49/60,135/256,35/64⟩ := coverOfChecked ⟨decode "BDXbbbDba", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨5/256,11/512,259/320,49/60,65/128,35/64⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier19 : LocalCover 1 ⟨5/256,11/512,77/96,49/60,65/128,35/64⟩ := joinCovers .delta node2 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
