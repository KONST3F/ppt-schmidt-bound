import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨9/512,19/1024,259/320,1561/1920,35/64,145/256⟩ := coverOfChecked ⟨decode "XBDdbDbbBDcbd", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨9/512,19/1024,1561/1920,49/60,35/64,145/256⟩ := coverOfChecked ⟨decode "XBcbc", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨9/512,19/1024,259/320,49/60,35/64,145/256⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨19/1024,5/256,259/320,49/60,35/64,145/256⟩ := coverOfChecked ⟨decode "DXdcXba", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨9/512,5/256,259/320,49/60,35/64,145/256⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨9/512,19/1024,259/320,49/60,145/256,75/128⟩ := coverOfChecked ⟨decode "DXBDbbbdXba", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨19/1024,5/256,259/320,49/60,145/256,75/128⟩ := coverOfChecked ⟨decode "DXbaa", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨9/512,5/256,259/320,49/60,145/256,75/128⟩ := joinCovers .beta node5 node6 (by decide +kernel) (by decide +kernel)
theorem frontier26 : LocalCover 1 ⟨9/512,5/256,259/320,49/60,35/64,75/128⟩ := joinCovers .x node4 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
