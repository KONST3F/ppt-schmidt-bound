import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨5/256,11/512,77/96,259/320,75/128,5/8⟩ := coverOfChecked ⟨decode "XBDXbbbDbaBDbaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨5/256,11/512,259/320,49/60,75/128,5/8⟩ := coverOfChecked ⟨decode "Xba", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨5/256,11/512,77/96,49/60,75/128,5/8⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨11/512,3/128,77/96,49/60,75/128,5/8⟩ := coverOfChecked ⟨decode "DXcaa", by decide +kernel⟩
theorem frontier31 : LocalCover 1 ⟨5/256,3/128,77/96,49/60,75/128,5/8⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨3/128,7/256,91/120,63/80,15/32,35/64⟩ := coverOfChecked ⟨decode "DaXBccBcDbXbc", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨7/256,1/32,91/120,63/80,15/32,35/64⟩ := coverOfChecked ⟨decode "DcXcBDccDbb", by decide +kernel⟩
theorem frontier32 : LocalCover 1 ⟨3/128,1/32,91/120,63/80,15/32,35/64⟩ := joinCovers .beta node5 node6 (by decide +kernel) (by decide +kernel)
end PPT.Five
