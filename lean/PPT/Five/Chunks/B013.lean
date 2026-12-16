import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨11/512,3/128,77/96,259/320,65/128,35/64⟩ := coverOfChecked ⟨decode "XBDbbcBDbbDba", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨11/512,3/128,259/320,49/60,65/128,35/64⟩ := coverOfChecked ⟨decode "XBcbBba", by decide +kernel⟩
theorem frontier20 : LocalCover 1 ⟨11/512,3/128,77/96,49/60,65/128,35/64⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
theorem frontier21 : LocalCover 1 ⟨1/64,5/256,63/80,77/96,35/64,5/8⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
theorem frontier22 : LocalCover 1 ⟨1/64,9/512,77/96,259/320,35/64,75/128⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
end PPT.Five
