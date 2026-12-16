import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨9/512,19/1024,77/96,259/320,65/128,135/256⟩ := coverOfChecked ⟨decode "DbXBccBcDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨19/1024,5/256,77/96,259/320,65/128,135/256⟩ := coverOfChecked ⟨decode "DdXcBcb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨9/512,5/256,77/96,259/320,65/128,135/256⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨9/512,19/1024,77/96,259/320,135/256,35/64⟩ := coverOfChecked ⟨decode "DbXBcDbcBcDbc", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨19/1024,5/256,77/96,259/320,135/256,35/64⟩ := coverOfChecked ⟨decode "DdXBDbbcBDcbd", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨9/512,5/256,77/96,259/320,135/256,35/64⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier14 : LocalCover 1 ⟨9/512,5/256,77/96,259/320,65/128,35/64⟩ := joinCovers .x node2 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
