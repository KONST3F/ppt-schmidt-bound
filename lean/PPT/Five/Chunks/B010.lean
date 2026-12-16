import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨5/256,3/128,63/80,77/96,15/32,65/128⟩ := coverOfChecked ⟨decode "BDbXbBccDdXac", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨5/256,11/512,63/80,77/96,65/128,35/64⟩ := coverOfChecked ⟨decode "DbXBcDccBcDcXbc", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨11/512,3/128,63/80,77/96,65/128,35/64⟩ := coverOfChecked ⟨decode "DdXBDbbdBDdcDbb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨5/256,3/128,63/80,77/96,65/128,35/64⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier17 : LocalCover 1 ⟨5/256,3/128,63/80,77/96,15/32,35/64⟩ := joinCovers .x node0 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
