import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,125/256,255/512⟩ := coverOfChecked ⟨decode "BDXbbXaaDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,29/2048,1589/1920,133/160,255/512,65/128⟩ := coverOfChecked ⟨decode "DXBbbBbbXbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨29/2048,15/1024,1589/1920,133/160,255/512,65/128⟩ := coverOfChecked ⟨decode "DXaab", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,255/512,65/128⟩ := joinCovers .beta node1 node2 (by decide +kernel) (by decide +kernel)
theorem frontier86 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,125/256,65/128⟩ := joinCovers .x node0 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨15/1024,1/64,791/960,1589/1920,125/256,255/512⟩ := coverOfChecked ⟨decode "BDcbDba", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨15/1024,1/64,791/960,1589/1920,255/512,65/128⟩ := coverOfChecked ⟨decode "BDXbbbDba", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨15/1024,1/64,791/960,1589/1920,125/256,65/128⟩ := joinCovers .x node5 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨15/1024,1/64,1589/1920,133/160,125/256,65/128⟩ := coverOfChecked ⟨decode "XBDaabBDbab", by decide +kernel⟩
theorem frontier87 : LocalCover 1 ⟨15/1024,1/64,791/960,133/160,125/256,65/128⟩ := joinCovers .delta node7 node8 (by decide +kernel) (by decide +kernel)
theorem frontier88 : LocalCover 1 ⟨3/256,7/512,49/60,791/960,65/128,35/64⟩ := coverOfChecked ⟨decode "b", by decide +kernel⟩
end PPT.Five
