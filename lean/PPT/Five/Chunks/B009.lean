import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨9/512,19/1024,259/320,1561/1920,135/256,35/64⟩ := coverOfChecked ⟨decode "XBDcbDbbBDdbDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨9/512,19/1024,1561/1920,49/60,135/256,35/64⟩ := coverOfChecked ⟨decode "XBDbbbBDbab", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨9/512,19/1024,259/320,49/60,135/256,35/64⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨19/1024,5/256,259/320,49/60,135/256,35/64⟩ := coverOfChecked ⟨decode "DXBcbBcbXbb", by decide +kernel⟩
theorem frontier16 : LocalCover 1 ⟨9/512,5/256,259/320,49/60,135/256,35/64⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
