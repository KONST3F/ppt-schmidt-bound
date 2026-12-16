import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨9/512,19/1024,77/96,259/320,35/64,145/256⟩ := coverOfChecked ⟨decode "DbXBcDbcBcDbc", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨19/1024,5/256,77/96,259/320,35/64,145/256⟩ := coverOfChecked ⟨decode "DdXBDcbdBDbbc", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨9/512,5/256,77/96,259/320,35/64,145/256⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨9/512,19/1024,77/96,259/320,145/256,75/128⟩ := coverOfChecked ⟨decode "DbXBcDbbBcDbb", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨19/1024,5/256,77/96,259/320,145/256,75/128⟩ := coverOfChecked ⟨decode "DdXBDbbbd", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨9/512,5/256,77/96,259/320,145/256,75/128⟩ := joinCovers .beta node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier25 : LocalCover 1 ⟨9/512,5/256,77/96,259/320,35/64,75/128⟩ := joinCovers .x node2 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
