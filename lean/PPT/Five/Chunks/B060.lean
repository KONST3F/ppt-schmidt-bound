import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,125/256,255/512⟩ := coverOfChecked ⟨decode "BDbXbbDcc", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨15/1024,31/2048,49/60,105/128,255/512,65/128⟩ := coverOfChecked ⟨decode "DbXBcbBcc", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨31/2048,1/64,49/60,105/128,255/512,65/128⟩ := coverOfChecked ⟨decode "DXbBbbXbc", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,255/512,65/128⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
private theorem node4 : LocalCover 1 ⟨15/1024,1/64,49/60,105/128,125/256,65/128⟩ := joinCovers .x node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,125/256,255/512⟩ := coverOfChecked ⟨decode "BDXbbXbbDbb", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨15/1024,31/2048,105/128,791/960,255/512,65/128⟩ := coverOfChecked ⟨decode "DXcBDbbbXbc", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨31/2048,1/64,105/128,791/960,255/512,65/128⟩ := coverOfChecked ⟨decode "DXbbXbb", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,255/512,65/128⟩ := joinCovers .beta node6 node7 (by decide +kernel) (by decide +kernel)
private theorem node9 : LocalCover 1 ⟨15/1024,1/64,105/128,791/960,125/256,65/128⟩ := joinCovers .x node5 node8 (by decide +kernel) (by decide +kernel)
theorem frontier82 : LocalCover 1 ⟨15/1024,1/64,49/60,791/960,125/256,65/128⟩ := joinCovers .delta node4 node9 (by decide +kernel) (by decide +kernel)
end PPT.Five
