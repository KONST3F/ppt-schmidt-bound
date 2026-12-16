import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨17/1024,9/512,259/320,1561/1920,135/256,35/64⟩ := coverOfChecked ⟨decode "XBcDcXbbBcDcXbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨17/1024,9/512,1561/1920,49/60,135/256,275/512⟩ := coverOfChecked ⟨decode "BDXccXbbDcb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨17/1024,9/512,1561/1920,49/60,275/512,35/64⟩ := coverOfChecked ⟨decode "BDXccXbbDcb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨17/1024,9/512,1561/1920,49/60,135/256,35/64⟩ := joinCovers .x node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier13 : LocalCover 1 ⟨17/1024,9/512,259/320,49/60,135/256,35/64⟩ := joinCovers .delta node0 node3 (by decide +kernel) (by decide +kernel)
end PPT.Five
