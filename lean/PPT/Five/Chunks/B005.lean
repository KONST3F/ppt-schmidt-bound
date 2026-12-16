import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨1/64,17/1024,259/320,1561/1920,135/256,35/64⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨1/64,33/2048,1561/1920,49/60,135/256,275/512⟩ := coverOfChecked ⟨decode "DbXBbDbbBbDbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨33/2048,17/1024,1561/1920,49/60,135/256,275/512⟩ := coverOfChecked ⟨decode "DdXcBcb", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,135/256,275/512⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨1/64,33/2048,1561/1920,49/60,275/512,35/64⟩ := coverOfChecked ⟨decode "DbXBbDbbBbDbb", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨33/2048,17/1024,1561/1920,49/60,275/512,35/64⟩ := coverOfChecked ⟨decode "DdXcc", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,275/512,35/64⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨1/64,17/1024,1561/1920,49/60,135/256,35/64⟩ := joinCovers .x node3 node6 (by decide +kernel) (by decide +kernel)
theorem frontier12 : LocalCover 1 ⟨1/64,17/1024,259/320,49/60,135/256,35/64⟩ := joinCovers .delta node0 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
